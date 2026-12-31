module

public import MobilityMatters.Assemble.Matter.Core
public import MobilityMatters.Assemble.Matter.Amoebot
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Orientation.Chirality
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Scheduler.Weak
public import MobilityMatters.Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation.Adversarial
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Memory.Oblivious
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Shape.Holes
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Connectivity.Connected
public import MobilityMatters.Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement.Moving
public import MobilityMatters.Assemble.Matter.Assumptions.Goal.CoatingAmoebots
public import MobilityMatters.Assemble.Matter.Silbot
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.CoatingAmoebots.Models.Common

@[expose] public section

/-!
# The model of the variant `silbot` of the family `coating-amoebots`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.CoatingAmoebots.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

/-- The **axes** of the variant "SILBOT, chirality, deterministic" of the
family `coating-amoebots`, as the survey records them: `memory = oblivious`,
`orientation = chirality`, `scheduler = weak`. The axes the variant does not
record are the defaults of the family. The **fault budget** of the variant is
`f = 0`: the number of agents that may misbehave is a parameter of the variant
and not of the instance. -/
def axes_silbot : MatterAxes where
  orientation := .chirality
  scheduler := .weak
  memory := .oblivious
  algorithm := .deterministic
  shape := .holes
  connectivity := .connected
  mechanism := .rotation
  space := .threeD
  movement := .moving
  faultBudget := 0
  faultsConsistent := by decide

/-- The **meanings of the assumptions** of the variant "SILBOT, chirality,
deterministic" of the family `coating-amoebots`: one value file per assumption
of the amoebot assembler (`scripts/matter_assumption_files.json`). The model
below is the SILBOT engine's (hub task 145), which reads
`Assemble.Matter.Silbot.coatingReading` instead; the orientation, start shape
and connectivity of that reading are these files'
(`model_silbot_readings_agree`) and its goal is this goal
(`model_silbot_goal_bridge`). -/
def parts_silbot : Assemble.Matter.Amoebot.Parts where
  orientation := Assemble.Matter.Assumptions.Model.Orientation.Chirality.meaning
  scheduler := Assemble.Matter.Assumptions.Model.Scheduler.Weak.meaning
  activation := Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation.Adversarial.meaning
  memory := Assemble.Matter.Assumptions.Model.Memory.Oblivious.meaning
  shape := Assemble.Matter.Assumptions.Model.Shape.Holes.meaning
  connectivity := Assemble.Matter.Assumptions.Model.Connectivity.Connected.meaning
  movement := Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement.Moving.meaning
  goal := Assemble.Matter.Assumptions.Goal.CoatingAmoebots.meaning

/-- The **model** of the variant "SILBOT, chirality, deterministic" of the
family `coating-amoebots`: the particles coat the object
([Derakhshandeh2017Coating]), scored by the number of **rounds**.

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Navarra2023Coating] and their Lean reading** (hub task
132, step-1 contract of 17 Nov 2026; SILBOT engine of hub task 145, routed 29
Nov 2026).

Reading `Silbot.coatingReading`: two hops with exterior awareness, from the
coating source's clause "particles have the so called exterior awareness ... A
particle can distinguish whether a node v within its visibility range is cont,
exp, in, out or obj" (§2, PDF pp. 4-5, LIPIcs 25:4-25:5); `CommonChirality`
(p.5), fixed per particle; fair asynchronous scheduler (`Silbot.Fair`), time
on `Epoch` rounds (rounds = every particle activated, p.6); start
`ConnectedShape` of the particles; connectivity kept over occupied and
semi-occupied nodes (`StaysConnected`).

Declared deviations (hub task 145): IN/OUT is read on the holes of the
occupied nodes only, so a semi-occupied node counts as empty; there is no
`obj` reading; an empty node enclosed partly by the object (a hole in the
source: "enclosed by particles and possibly by the object") reads OUT; the
object has no physics: particles neither see it nor are kept out of it (E7),
it is read only by the goal.

Space: the triangular lattice (hexagonal cells, p.4); the labels `space`,
`mechanism` are unread (F1).

Object and start: "an object occupying a connected and convex set of nodes"
(p.4); "particles are all contracted and along with the object and possible
holes, they constitute a connected set of nodes" (p.5); n ≥ |EP| (Def. 2 p.7):
the input is the family's `True`, so any object, the empty one included, is
admitted (D1); the paper's reading is `Survey.CoatingAmoebots.ValidSilbot`
(convexity read as geodesic convexity).

Moves: "A particle cannot revoke its expansion", "contractions are automatic",
expansion toward a node that may be occupied (p.5, p.14): the SILBOT physics
(D12 resolved).

Goal: "there exists a time t after which no expansion occurs and ... i) the
configuration is simply connected; ii) the external perimeter EP is fully
occupied" (Def. 2 p.7): the model reads `Specs.Coats` on the occupied and
semi-occupied nodes (`Silbot.coatAt`, `model_silbot_goal_bridge`,
`Silbot.coat_bridge`; multi-layer, some round, E6), which Navarra's final
configuration need not meet for n > |EP|; the paper's reading is
`Survey.CoatingAmoebots.GoalSilbotStable`.

Consequence: the result, lower bound and optimality rows stay NOT STATED
(`RESULT_NOT_STATED`, hub task 132): the object has no physics and the empty
object is admitted (D1), for which no run coats; they wait for the
object-aware engine follow-up. The two open questions stay text-only
placeholders.

Engine (hub task 145, accepted 29 Nov 2026, Lean b113b1df3; routed by the
coordinator's 2b of 29 Nov 2026): `Assemble.Matter.Silbot.model` with the
reading `Silbot.coatingReading` (`Assemble/Matter/Silbot.lean`). A SILBOT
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
-- `Assemble/Matter/Silbot.lean` ): the reading `coatingReading`. It is not the
-- old engine's model (its programs are SILBOT programs), so it has no equality
-- in `Assemble/Matter/SplitCheckVariants.lean`.
noncomputable def model_silbot : Model :=
  Assemble.Matter.Silbot.model (axesToAssumptions axes_silbot familyGoal) Assemble.Matter.Silbot.coatingReading

/-- **The SILBOT reading agrees with the variant's assumption files** (hub
task 145 2b): the orientation, the start shape and the connectivity condition
of `coatingReading` are those of `parts_silbot`. -/
theorem model_silbot_readings_agree :
    (∀ {n : ℕ} (o : Fin n → MobilityMatters.Matter.LocalOrientation),
      Assemble.Matter.Silbot.coatingReading.orient o ↔ parts_silbot.orientation.holds o) ∧
    (∀ S, Assemble.Matter.Silbot.coatingReading.shape S ↔ parts_silbot.shape.holds S) ∧
    (∀ S T, Assemble.Matter.Silbot.coatingReading.conn S T ↔ parts_silbot.connectivity.holds T S) :=
  ⟨fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩

/-- **The goal of the routed model** (hub task 145 2b): on the shapes `c` of
an amoebot execution `e` (`Silbot.Traces`), the reading's `taskAt`, `task` and
`input` are those of the variant's goal `parts_silbot.goal`
(`Silbot.coat_bridge`). -/
theorem model_silbot_goal_bridge {k q : ℕ} (p : MatterProgram k q) (w : MatterInstance)
    (e : MobilityMatters.Common.Execution (MobilityMatters.Matter.amoebaSystem (Fin w.n))
      (p.toAlgorithm w.n))
    (c : ℕ → Fin w.n → Assemble.Matter.Silbot.Shape) (h : Assemble.Matter.Silbot.Traces e c) :
    (∀ T, parts_silbot.goal.taskAt p w e T ↔ Assemble.Matter.Silbot.coatingReading.taskAt w c T) ∧
    (parts_silbot.goal.task p w e ↔ Assemble.Matter.Silbot.coatingReading.task w c) ∧
    (parts_silbot.goal.input w ↔ Assemble.Matter.Silbot.coatingReading.input w) :=
  Assemble.Matter.Silbot.coat_bridge p w e c h

/-- The team belongs to the instance. -/
theorem model_silbot_teamAt (u : model_silbot.Algo) (w : model_silbot.World) :
    model_silbot.teamAt u w = model_silbot.team w := by
  rfl

end MobilityMatters.Survey.CoatingAmoebots.Models
