module

public import MobilityMatters.Assemble.Matter.Core
public import MobilityMatters.Assemble.Matter.Amoebot
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Orientation.None
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Scheduler.Weak
public import MobilityMatters.Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation.Adversarial
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Memory.Oblivious
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Shape.Holes
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Connectivity.Connected
public import MobilityMatters.Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement.Moving
public import MobilityMatters.Assemble.Matter.Assumptions.Goal.LeaderElectionAmoebots
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.Common

@[expose] public section

/-!
# The model of the variant `silbot_holes` of the family `leader-election-amoebots`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.LeaderElectionAmoebots.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

/-- The **axes** of the variant "SILBOT with holes" of the family
`leader-election-amoebots`, as the survey records them: `memory = oblivious`,
`movement = moving`, `scheduler = weak`. The axes the variant does not record
are the defaults of the family. The **fault budget** of the variant is
`f = 0`: the number of agents that may misbehave is a parameter of the variant
and not of the instance. -/
def axes_silbot_holes : MatterAxes where
  orientation := .none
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

/-- The **meanings of the assumptions** of the variant "SILBOT with holes" of
the family `leader-election-amoebots`: one value file per assumption its
assembler reads (the split of the engine by assumption,
`scripts/matter_assumption_files.json`, 13 Nov 2026). -/
def parts_silbot_holes : Assemble.Matter.Amoebot.Parts where
  orientation := Assemble.Matter.Assumptions.Model.Orientation.None.meaning
  scheduler := Assemble.Matter.Assumptions.Model.Scheduler.Weak.meaning
  activation := Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation.Adversarial.meaning
  memory := Assemble.Matter.Assumptions.Model.Memory.Oblivious.meaning
  shape := Assemble.Matter.Assumptions.Model.Shape.Holes.meaning
  connectivity := Assemble.Matter.Assumptions.Model.Connectivity.Connected.meaning
  movement := Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement.Moving.meaning
  goal := Assemble.Matter.Assumptions.Goal.LeaderElectionAmoebots.meaning

/-- The **model** of the variant "SILBOT with holes" of the family
`leader-election-amoebots`: the particles elect a leader
([Derakhshandeh2015Leader]), scored by the number of **rounds**.

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [DAngelo2020Silent] and their Lean reading** (hub task
275, 25 Nov 2026; contract of 25 Nov 2026, approved with conditions).

Start: Thm 3 (p. 207630), "any connected configuration of contracted
particles": `ConnectedShape` (shape `holes` ) and the uniform `p.init`;
expanded starts are also admitted (E3; target predicate `InitiallyContracted`
).

Exterior awareness (Def. 3, p. 207629: a particle can "distinguish whether a
node v within its visibility range is either CONT, EXP, IN or OUT"), needed by
CHLE (Thm 3): not an assumption of this variant and no reading in the engine;
Thm 2 (p. 207628, impossibility) holds without it. The split into a plain and
an exterior-awareness variant awaits the user's survey-data decision.

Space: hexagonal cells, the triangular lattice (§II): match; the labels
`space := .threeD`, `mechanism := .rotation` are not read (engine finding F1).

Particles: anonymous, silent, oblivious, deterministic, two shapes
CONTRACTED/EXPANDED (§I-II): `Memory/Oblivious` (`k ≤ 1`), `Light := Unit`
(E1). The paper's leaders are read off the shape (p. 207623: LEADER =
contracted with at most two other contracted adjacent particles in view;
NON-LEADER = expanded); the model reads them from the one program state (N1,
E6).

View: "up to a distance of 2-hops" (p. 207621); "without communication, 1-hop
visibility is not enough for a particle to decide whether it is a LEADER" (p.
207623): `AmpView`, the six neighbours (engine finding SILBOT).

Moves: expansion along an edge toward a possibly occupied node, committed and
irrevocable, forced contraction, semi-occupied nodes (pp. 207622-3): the
engine expands only into an empty node (`moveFrom`), may revoke
(`contractHead`) or hand over, and `Connectivity/Connected` (`StaysConnected`)
reads occupied nodes only (engine finding SILBOT).

Orientation: no chirality and no common direction (p. 207622):
`Orientation/None`, re-chosen every round (E2), harmless for oblivious rules.

Scheduler: fully asynchronous, fair, non-atomic with stale views (p. 207622):
`Scheduler/Weak`, the fair round-atomic runs (E4); the stale-view adversary is
not available. Activation: the file
`Family/ScatteringAmoebots/Activation/Adversarial` (a scattering-family file
whose meaning is the plain run; no effect on this variant).

Time: a round is "the time within which all particles have been activated and
concluded their activation at least once" (p. 207622): `MatterEpochs` (E5), a
match.

Goal: Def. 1 (p. 207623), "exactly one, two, or three mutually adjacent
particles that are LEADER", every other particle NON-LEADER, connectivity
kept: the model reads the family goal `ExecutionGoal` (exactly one leader,
from the state; E6). Target: `GoalSilbotLeaders`
(Survey/LeaderElectionAmoebots/Goal.lean) with `leader := contracted`, at most
three leaders, connectivity over occupied and semi-occupied nodes once hub
task 145 lands.

NOT STATED: the rows [DAngelo2020Silent] (Thm 3) and optimal time (the plain
`QuestionT`, which holds over this model only by N1, a vacuous reading of Thm
2) (reviewed table `RESULT_NOT_STATED` of `scripts/formalize.py` ); restated
after the planned hub task 145, the goal fix and the survey split. The lower
bound (Thm 2) and the open question are text only.

Engine readings (hub task 275): N1 (hub task 273): oblivious programs have one
state and the goal reads leadership from the state, so for n >= 2 no program
elects (`ObliviousNoElection.not_solves_of_oblivious`). Engine finding SILBOT
(hub task 132 D11/D12, hub task 134 D4/D5, task 275 E9/E10): 1-hop occupancy
view without exterior awareness; expansion only into an empty node, revocable
(`contractHead`) or handed over, while SILBOT expands toward a possibly
occupied node, "cannot revoke its expansion once committed" and contracts by
force; connectivity reads occupied nodes only, SILBOT's reads occupied and
semi-occupied nodes. Lean algorithms are not SILBOT algorithms (neither a
subset nor a superset), so neither proofs nor refutations transfer until the
planned hub task 145.

Engine readings (hub task 272, pilot audit of the matter engine; engine
findings E1-E6): E1, no communication: `MatterProgram.toAlgorithm` passes
`fun _ => none` as the neighbours' flags, the view `AmpView` is occupancy only
and the lights are `Unit`, so a particle's next state depends only on its own
state and the occupancy around it; no program solves the admitted two-particle
line (T272.rows_false, ownscratch/lane3/t272/Sanity.lean). E2: the orientation
`Adv` is chosen anew every round. E3: expanded starts are admitted (the family
`input` is `True` ). E4: the weak scheduler admits every fair round schedule,
FSYNC included, with no Lock. E5: a `MatterEpoch` needs every particle
activated once. E6: the model reads the family goal `ExecutionGoal`, not the
per-variant goal of Survey/LeaderElectionAmoebots/Goal.lean. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/matter_assumption_files.json` );
-- it is the model `assembleT axes_silbot_holes familyGoal` of the old engine
-- (`Assemble/Matter/SplitCheckVariants.lean`).
noncomputable def model_silbot_holes : Model :=
  Assemble.Matter.Amoebot.assembleT axes_silbot_holes familyGoal parts_silbot_holes

/-- The team belongs to the instance. -/
theorem model_silbot_holes_teamAt (u : model_silbot_holes.Algo) (w : model_silbot_holes.World) :
    model_silbot_holes.teamAt u w = model_silbot_holes.team w := by
  exact Assemble.Matter.Amoebot.assembleT_teamAt _ _ u w

end MobilityMatters.Survey.LeaderElectionAmoebots.Models
