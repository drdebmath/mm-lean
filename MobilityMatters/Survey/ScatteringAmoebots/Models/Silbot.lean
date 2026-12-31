module

public import MobilityMatters.Assemble.Matter.Core
public import MobilityMatters.Assemble.Matter.Amoebot
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Orientation.None
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Scheduler.Weak
public import MobilityMatters.Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation.Adversarial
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
# The model of the variant `silbot` of the family `scattering-amoebots`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.ScatteringAmoebots.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

/-- The **axes** of the variant "SILBOT" of the family `scattering-amoebots`,
as the survey records them: `memory = oblivious`, `scheduler = weak`. The axes
the variant does not record are the defaults of the family. The **fault
budget** of the variant is `f = 0`: the number of agents that may misbehave is
a parameter of the variant and not of the instance. -/
def axes_silbot : MatterAxes where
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

/-- The **meanings of the assumptions** of the variant "SILBOT" of the family
`scattering-amoebots`: one value file per assumption of the amoebot assembler
(`scripts/matter_assumption_files.json`). The model below is the SILBOT
engine's (hub task 145), which reads
`Assemble.Matter.Silbot.scatteringReading` instead; the orientation, start
shape and connectivity of that reading are these files'
(`model_silbot_readings_agree`) and its goal is this goal
(`model_silbot_goal_bridge`). -/
def parts_silbot : Assemble.Matter.Amoebot.Parts where
  orientation := Assemble.Matter.Assumptions.Model.Orientation.None.meaning
  scheduler := Assemble.Matter.Assumptions.Model.Scheduler.Weak.meaning
  activation := Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation.Adversarial.meaning
  memory := Assemble.Matter.Assumptions.Model.Memory.Oblivious.meaning
  shape := Assemble.Matter.Assumptions.Model.Shape.Any.meaning
  connectivity := Assemble.Matter.Assumptions.Model.Connectivity.Free.meaning
  movement := Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement.Moving.meaning
  goal := Assemble.Matter.Assumptions.Goal.ScatteringAmoebots.meaning

/-- The **model** of the variant "SILBOT" of the family `scattering-amoebots`:
the particles scatter ([Navarra2025Scattering]), scored by the number of
**rounds**.

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Navarra2025Scattering] and their Lean reading** (hub
task 134, contract of 17 Nov 2026; SILBOT engine of hub task 145, routed 29
Nov 2026).

Reading `Silbot.scatteringReading`: the one-hop view of §4 (p. 5: "we slightly
change the SILBOT model by assuming just one hop visibility"; Thm 4), no
exterior awareness; `NoOrientation` ("particles do not share any common
orientation nor chirality", p. 6), fixed per particle; any placement of
contracted particles (shape `True`, input `InitiallyContracted`, the family
input `ContractedInit` by `Silbot.scatter_bridge`; §4.1.2 p. 6, Thm 4's start
Fig. 3b is disconnected); no connectivity condition on the run (Def. 4 p. 2).

Activation: adversarial and fair (`Silbot.Fair`), as in Thm 4 (p. 5); time on
`Epoch` rounds.

Goal: Def. 4 (p. 2): from some time on the occupied and semi-occupied nodes
are pairwise non-adjacent and constant: `Specs.ScattersParticles`
(Survey/ScatteringAmoebots/Goal.lean), read by `Silbot.scatterAt`
(`model_silbot_goal_bridge`, `Silbot.scatter_bridge` ). No obstacles: Thm 7
(p. 7) is not stated.

Rows: lb_Navarra2025Scattering_silbot_0 and optimal_time_silbot (Thm 4,
`QuestionOnT` on three particles) STATED ONLY over this model.
open_silbot_scattering_amoebots_0 (the 2-hop view) is text only: the 2-hop
reading is not this variant's.

Engine (hub task 145, accepted 29 Nov 2026, Lean b113b1df3; routed by the
coordinator's 2b of 29 Nov 2026): `Assemble.Matter.Silbot.model` with the
reading `Silbot.scatteringReading` (`Assemble/Matter/Silbot.lean`). A SILBOT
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
-- `Assemble/Matter/Silbot.lean` ): the reading `scatteringReading`. It is not
-- the old engine's model (its programs are SILBOT programs), so it has no
-- equality in `Assemble/Matter/SplitCheckVariants.lean`.
noncomputable def model_silbot : Model :=
  Assemble.Matter.Silbot.model (axesToAssumptions axes_silbot familyGoal) Assemble.Matter.Silbot.scatteringReading

/-- **The SILBOT reading agrees with the variant's assumption files** (hub
task 145 2b): the orientation, the start shape and the connectivity condition
of `scatteringReading` are those of `parts_silbot`. -/
theorem model_silbot_readings_agree :
    (∀ {n : ℕ} (o : Fin n → MobilityMatters.Matter.LocalOrientation),
      Assemble.Matter.Silbot.scatteringReading.orient o ↔ parts_silbot.orientation.holds o) ∧
    (∀ S, Assemble.Matter.Silbot.scatteringReading.shape S ↔ parts_silbot.shape.holds S) ∧
    (∀ S T, Assemble.Matter.Silbot.scatteringReading.conn S T ↔ parts_silbot.connectivity.holds T S) :=
  ⟨fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩

/-- **The goal of the routed model** (hub task 145 2b): on the shapes `c` of
an amoebot execution `e` (`Silbot.Traces`), the reading's `taskAt`, `task` and
`input` are those of the variant's goal `parts_silbot.goal`
(`Silbot.scatter_bridge`). -/
theorem model_silbot_goal_bridge {k q : ℕ} (p : MatterProgram k q) (w : MatterInstance)
    (e : MobilityMatters.Common.Execution (MobilityMatters.Matter.amoebaSystem (Fin w.n))
      (p.toAlgorithm w.n))
    (c : ℕ → Fin w.n → Assemble.Matter.Silbot.Shape) (h : Assemble.Matter.Silbot.Traces e c) :
    (∀ T, parts_silbot.goal.taskAt p w e T ↔ Assemble.Matter.Silbot.scatteringReading.taskAt w c T) ∧
    (parts_silbot.goal.task p w e ↔ Assemble.Matter.Silbot.scatteringReading.task w c) ∧
    (parts_silbot.goal.input w ↔ Assemble.Matter.Silbot.scatteringReading.input w) :=
  Assemble.Matter.Silbot.scatter_bridge p w e c h

/-- The team belongs to the instance. -/
theorem model_silbot_teamAt (u : model_silbot.Algo) (w : model_silbot.World) :
    model_silbot.teamAt u w = model_silbot.team w := by
  rfl

end MobilityMatters.Survey.ScatteringAmoebots.Models
