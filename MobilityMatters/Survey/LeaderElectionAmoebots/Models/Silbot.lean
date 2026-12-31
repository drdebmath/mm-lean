module

public import MobilityMatters.Assemble.Matter.Core
public import MobilityMatters.Assemble.Matter.Amoebot
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Orientation.None
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Scheduler.Weak
public import MobilityMatters.Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation.Adversarial
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Memory.Oblivious
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Shape.SimplyConnected
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Connectivity.Connected
public import MobilityMatters.Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement.Moving
public import MobilityMatters.Assemble.Matter.Assumptions.Goal.LeaderElectionAmoebots
public import MobilityMatters.Assemble.Matter.Silbot
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.Common

@[expose] public section

/-!
# The model of the variant `silbot` of the family `leader-election-amoebots`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.LeaderElectionAmoebots.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

/-- The **axes** of the variant "Silent oblivious particles (SILBOT)" of the
family `leader-election-amoebots`, as the survey records them:
`memory = oblivious`, `movement = moving`, `scheduler = weak`,
`shape = simply-connected`. The axes the variant does not record are the
defaults of the family. The **fault budget** of the variant is `f = 0`: the
number of agents that may misbehave is a parameter of the variant and not of
the instance. -/
def axes_silbot : MatterAxes where
  orientation := .none
  scheduler := .weak
  memory := .oblivious
  algorithm := .deterministic
  shape := .simplyConnected
  connectivity := .connected
  mechanism := .rotation
  space := .threeD
  movement := .moving
  faultBudget := 0
  faultsConsistent := by decide

/-- The **meanings of the assumptions** of the variant "Silent oblivious
particles (SILBOT)" of the family `leader-election-amoebots`: one value file
per assumption of the amoebot assembler
(`scripts/matter_assumption_files.json`). The model below is the SILBOT
engine's (hub task 145), which reads `Assemble.Matter.Silbot.leaderReading`
instead; the orientation, start shape and connectivity of that reading are
these files' (`model_silbot_readings_agree`) and its goal is this goal
(`model_silbot_goal_bridge`). -/
def parts_silbot : Assemble.Matter.Amoebot.Parts where
  orientation := Assemble.Matter.Assumptions.Model.Orientation.None.meaning
  scheduler := Assemble.Matter.Assumptions.Model.Scheduler.Weak.meaning
  activation := Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation.Adversarial.meaning
  memory := Assemble.Matter.Assumptions.Model.Memory.Oblivious.meaning
  shape := Assemble.Matter.Assumptions.Model.Shape.SimplyConnected.meaning
  connectivity := Assemble.Matter.Assumptions.Model.Connectivity.Connected.meaning
  movement := Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement.Moving.meaning
  goal := Assemble.Matter.Assumptions.Goal.LeaderElectionAmoebots.meaning

/-- The **model** of the variant "Silent oblivious particles (SILBOT)" of the
family `leader-election-amoebots`: one, two or three mutually adjacent
contracted particles are the leaders and every other particle is expanded,
with the occupied and semi-occupied nodes kept connected ([DAngelo2020Silent],
Def. 1; `GoalSilbotLeaders`, the SILBOT engine of hub task 145).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [DAngelo2020Silent] and their Lean reading** (hub task
275, contract of 25 Nov 2026, approved with conditions; SILBOT engine of hub
task 145, routed 29 Nov 2026).

Reading `Silbot.leaderReading` (`leaderGoal false false`): the 2-hop view ("up
to a distance of 2-hops", p. 207621; "without communication, 1-hop visibility
is not enough for a particle to decide whether it is a LEADER", p. 207623), no
exterior awareness; `NoOrientation` (no chirality and no common direction, p.
207622), fixed per particle; fair asynchronous scheduler (`Silbot.Fair`,
"activated within finite time and infinitely often", p. 207621); time on
`Epoch` rounds ("the time within which all particles have been activated and
concluded their activation at least once", p. 207622).

Start: "initially in a connected configuration where all particles are
CONTRACTED" (§II, p. 207623); Thm 1: deeply simply connected:
`SimplyConnectedShape` of the occupied nodes and the input
`InitiallyContracted` (E3 resolved; the family goal's input `True` is not
read).

Goal: Def. 1 (p. 207623): "exactly one, two, or three mutually adjacent
particles that are LEADER" (contracted), every other particle NON-LEADER
(expanded), connectivity kept over occupied and semi-occupied nodes: the
reading's task is `GoalSilbotLeaders`
(Survey/LeaderElectionAmoebots/Goal.lean) with `leader := contracted`
(`model_silbot_goal_bridge`, `Silbot.leaderAt_iff` ). The family goal
`ExecutionGoal` (one leader read from the state, E6) is not read, so N1 of hub
task 273 does not apply to this model.

Space: hexagonal cells, the triangular lattice (§II): match; the labels
`space`, `mechanism` are not read (F1).

Row: [DAngelo2020Silent] (Thm 1, O(n) rounds) STATED over this model (hub task
145 2b; it was NOT STATED by audit 275 over the old engine). Optimality rows
(moves, time): unknown, no declaration.

Engine (hub task 145, accepted 29 Nov 2026, Lean b113b1df3; routed by the
coordinator's 2b of 29 Nov 2026): `Assemble.Matter.Silbot.model` with the
reading `Silbot.leaderReading` (`Assemble/Matter/Silbot.lean`). A SILBOT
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
-- `Assemble/Matter/Silbot.lean` ): the reading `leaderReading`. It is not the
-- old engine's model (its programs are SILBOT programs), so it has no equality
-- in `Assemble/Matter/SplitCheckVariants.lean`.
noncomputable def model_silbot : Model :=
  Assemble.Matter.Silbot.model (axesToAssumptions axes_silbot familyGoal) Assemble.Matter.Silbot.leaderReading

/-- **The SILBOT reading agrees with the variant's assumption files** (hub
task 145 2b): the orientation, the start shape and the connectivity condition
of `leaderReading` are those of `parts_silbot`. -/
theorem model_silbot_readings_agree :
    (∀ {n : ℕ} (o : Fin n → MobilityMatters.Matter.LocalOrientation),
      Assemble.Matter.Silbot.leaderReading.orient o ↔ parts_silbot.orientation.holds o) ∧
    (∀ S, Assemble.Matter.Silbot.leaderReading.shape S ↔ parts_silbot.shape.holds S) ∧
    (∀ S T, Assemble.Matter.Silbot.leaderReading.conn S T ↔ parts_silbot.connectivity.holds T S) :=
  ⟨fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩

/-- **The goal of the routed model** (hub task 145 2b): the reading's task is
the SILBOT election goal `GoalSilbotLeaders` of
`Survey/LeaderElectionAmoebots/Goal.lean` (Def. 1 of [DAngelo2020Silent],
`leader := contracted`, at most three mutually adjacent leaders, connectivity
over occupied and semi-occupied nodes), and a fixed success time recovers it
(`Silbot.leaderAt_iff`). -/
theorem model_silbot_goal_bridge (w : MatterInstance) (c : ℕ → Fin w.n → Assemble.Matter.Silbot.Shape) :
    ((∃ T, Assemble.Matter.Silbot.leaderReading.taskAt w c T) ↔
      Survey.LeaderElectionAmoebots.GoalSilbotLeaders (Assemble.Matter.Silbot.electionRun c)) ∧
    (Assemble.Matter.Silbot.leaderReading.task w c ↔
      Survey.LeaderElectionAmoebots.GoalSilbotLeaders (Assemble.Matter.Silbot.electionRun c)) :=
  ⟨Assemble.Matter.Silbot.leaderAt_iff c, Iff.rfl⟩

/-- The team belongs to the instance. -/
theorem model_silbot_teamAt (u : model_silbot.Algo) (w : model_silbot.World) :
    model_silbot.teamAt u w = model_silbot.team w := by
  rfl

end MobilityMatters.Survey.LeaderElectionAmoebots.Models
