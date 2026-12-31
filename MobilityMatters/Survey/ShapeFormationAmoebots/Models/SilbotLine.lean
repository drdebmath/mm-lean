module

public import MobilityMatters.Assemble.Matter.Core
public import MobilityMatters.Assemble.Matter.Amoebot
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Orientation.Full
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Scheduler.Weak
public import MobilityMatters.Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation.Adversarial
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Memory.Oblivious
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Shape.Holes
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Connectivity.MayDisconnect
public import MobilityMatters.Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement.Moving
public import MobilityMatters.Assemble.Matter.Assumptions.Goal.ShapeFormationAmoebots.SilbotLine
public import MobilityMatters.Assemble.Matter.Silbot
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.ShapeFormationAmoebots.Models.Common

@[expose] public section

/-!
# The model of the variant `silbot_line` of the family `shape-formation-amoebots`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.ShapeFormationAmoebots.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

/-- The **axes** of the variant "SILBOT, full orientation" of the family
`shape-formation-amoebots`, as the survey records them:
`connectivity = may-disconnect`, `memory = oblivious`, `orientation = full`,
`scheduler = weak`. The axes the variant does not record are the defaults of
the family. The **fault budget** of the variant is `f = 0`: the number of
agents that may misbehave is a parameter of the variant and not of the
instance. -/
def axes_silbot_line : MatterAxes where
  orientation := .full
  scheduler := .weak
  memory := .oblivious
  algorithm := .deterministic
  shape := .holes
  connectivity := .mayDisconnect
  mechanism := .rotation
  space := .threeD
  movement := .moving
  faultBudget := 0
  faultsConsistent := by decide

/-- The **meanings of the assumptions** of the variant "SILBOT, full
orientation" of the family `shape-formation-amoebots`: one value file per
assumption of the amoebot assembler (`scripts/matter_assumption_files.json`).
The model below is the SILBOT engine's (hub task 145), which reads
`Assemble.Matter.Silbot.lineReading` instead; the orientation, start shape and
connectivity of that reading are these files'
(`model_silbot_line_readings_agree`) and its goal is this goal
(`model_silbot_line_goal_bridge`). -/
def parts_silbot_line : Assemble.Matter.Amoebot.Parts where
  orientation := Assemble.Matter.Assumptions.Model.Orientation.Full.meaning
  scheduler := Assemble.Matter.Assumptions.Model.Scheduler.Weak.meaning
  activation := Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation.Adversarial.meaning
  memory := Assemble.Matter.Assumptions.Model.Memory.Oblivious.meaning
  shape := Assemble.Matter.Assumptions.Model.Shape.Holes.meaning
  connectivity := Assemble.Matter.Assumptions.Model.Connectivity.MayDisconnect.meaning
  movement := Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement.Moving.meaning
  goal := Assemble.Matter.Assumptions.Goal.ShapeFormationAmoebots.SilbotLine.meaning

/-- The **model** of the variant "SILBOT, full orientation" of the family
`shape-formation-amoebots`: the particles form a line of `n` nodes along some
axis of the lattice, all contracted, and keep it, from a contracted start
([Navarra2023Line], Definitions 1-2; the variant's own goal
`ExecGoalAxisLine`, hub task 316), scored by the number of **rounds**; the
rows of this variant read the number of **moves** (`onMoves`).

The model is assembled from the axes of the variant and from the variant's own
goal; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Navarra2023Line] and their Lean reading** (hub task 316,
Step-1 contract of 23 Nov 2026, revision 1 approved with conditions 25 Nov
2026; SILBOT engine of hub task 145, routed 29 Nov 2026).

Reading `Silbot.lineReading`: the 2-hop view of the paper (pp. 2-3; L2
resolved), no exterior awareness; `FullOrientation`, a common compass fixed
for the run (p. 4; L4 and engine finding E2 resolved); fair asynchronous
scheduler (`Silbot.Fair`), time on `Epoch` rounds; start `ConnectedShape`
(holes allowed, Definition 1, p. 3) and contracted (`InitiallyContracted`);
connectivity `ConnectedAtEnds` (it may break during the run and holds at the
end, p. 6, Claim 4 p. 7).

Goal: "all the particles are contracted, connected and aligned" (Definition 2,
p. 4), on any of the three axes: the variant's own goal `ExecGoalAxisLine`
(`Assemble/Matter/Assumptions/Goal/ShapeFormationAmoebots/SilbotLine.lean`),
read on the shapes by `Silbot.lineAt` (`model_silbot_line_goal_bridge`,
`Silbot.line_bridge` ): a translate of `axisLine n a` for some axis `a`, kept,
every particle contracted from then on.

Particle body and atomicity: the SILBOT body (one node, and one edge when
expanded) with non-atomic binding moves (pp. 2-3): L3 and engine finding E4
resolved.

Moves: the model counts expansions and contractions (`work`); the sources
count node-to-node movements (Lemma 1, p. 9). `Silbot.movements_le_work` is
proved; `work ≤ 2 · movements + n` is not, so the moves optimality (Thm 3,
Θ(n²)) stays NOT STATED (`RESULT_NOT_STATED` of `scripts/formalize.py` ).

Rows: [Navarra2023Line] (Thm 2, Lemma 1: O(n²) moves, read on `work` ) and
[Navarra2025Scattering] (Thm 2: finite) STATED over this model (hub task 145
2b). The lower bound [Derakhshandeh2015Leader] (Lemma 7) is stated over it and
proved for the SILBOT model
(`Survey/ShapeFormationAmoebots/LineWorkLower.lean`,
`obligation_lb_Derakhshandeh2015Leader_silbot_line_0` ). The moves optimality
is NOT STATED (above).

Engine (hub task 145, accepted 29 Nov 2026, Lean b113b1df3; routed by the
coordinator's 2b of 29 Nov 2026): `Assemble.Matter.Silbot.model` with the
reading `Silbot.lineReading` (`Assemble/Matter/Silbot.lean`). A SILBOT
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
-- `Assemble/Matter/Silbot.lean` ): the reading `lineReading`. It is not the old
-- engine's model (its programs are SILBOT programs), so it has no equality in
-- `Assemble/Matter/SplitCheckVariants.lean`.
noncomputable def model_silbot_line : Model :=
  Assemble.Matter.Silbot.model (axesToAssumptions axes_silbot_line familyGoal) Assemble.Matter.Silbot.lineReading

/-- **The SILBOT reading agrees with the variant's assumption files** (hub
task 145 2b): the orientation, the start shape and the connectivity condition
of `lineReading` are those of `parts_silbot_line`. -/
theorem model_silbot_line_readings_agree :
    (∀ {n : ℕ} (o : Fin n → MobilityMatters.Matter.LocalOrientation),
      Assemble.Matter.Silbot.lineReading.orient o ↔ parts_silbot_line.orientation.holds o) ∧
    (∀ S, Assemble.Matter.Silbot.lineReading.shape S ↔ parts_silbot_line.shape.holds S) ∧
    (∀ S T, Assemble.Matter.Silbot.lineReading.conn S T ↔ parts_silbot_line.connectivity.holds T S) :=
  ⟨fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩

/-- **The goal of the routed model** (hub task 145 2b): on the shapes `c` of
an amoebot execution `e` (`Silbot.Traces`), the reading's `taskAt`, `task` and
`input` are those of the variant's goal `parts_silbot_line.goal`
(`Silbot.line_bridge`). -/
theorem model_silbot_line_goal_bridge {k q : ℕ} (p : MatterProgram k q) (w : MatterInstance)
    (e : MobilityMatters.Common.Execution (MobilityMatters.Matter.amoebaSystem (Fin w.n))
      (p.toAlgorithm w.n))
    (c : ℕ → Fin w.n → Assemble.Matter.Silbot.Shape) (h : Assemble.Matter.Silbot.Traces e c) :
    (∀ T, parts_silbot_line.goal.taskAt p w e T ↔ Assemble.Matter.Silbot.lineReading.taskAt w c T) ∧
    (parts_silbot_line.goal.task p w e ↔ Assemble.Matter.Silbot.lineReading.task w c) ∧
    (parts_silbot_line.goal.input w ↔ Assemble.Matter.Silbot.lineReading.input w) :=
  Assemble.Matter.Silbot.line_bridge p w e c h

/-- The team belongs to the instance. -/
theorem model_silbot_line_teamAt (u : model_silbot_line.Algo) (w : model_silbot_line.World) :
    model_silbot_line.teamAt u w = model_silbot_line.team w := by
  rfl

end MobilityMatters.Survey.ShapeFormationAmoebots.Models
