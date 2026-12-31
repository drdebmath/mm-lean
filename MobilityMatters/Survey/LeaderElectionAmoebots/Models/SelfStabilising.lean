module

public import MobilityMatters.Assemble.Matter.Core
public import MobilityMatters.Assemble.Matter.Amoebot
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Orientation.None
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Scheduler.Strong
public import MobilityMatters.Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation.Adversarial
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Memory.Constant
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Shape.SimplyConnected
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Connectivity.Connected
public import MobilityMatters.Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement.Stationary
public import MobilityMatters.Assemble.Matter.Assumptions.Goal.LeaderElectionAmoebots
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.Common

@[expose] public section

/-!
# The model of the variant `self_stabilising` of the family `leader-election-amoebots`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.LeaderElectionAmoebots.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

/-- The **axes** of the variant "Stationary, fair scheduler, no orientation,
no holes" of the family `leader-election-amoebots`, as the survey records
them: `memory = constant`, `movement = stationary`, `scheduler = strong`,
`shape = simply-connected`. The axes the variant does not record are the
defaults of the family. The **fault budget** of the variant is `f = 0`: the
number of agents that may misbehave is a parameter of the variant and not of
the instance. -/
def axes_self_stabilising : MatterAxes where
  orientation := .none
  scheduler := .strong
  memory := .constant
  algorithm := .deterministic
  shape := .simplyConnected
  connectivity := .connected
  mechanism := .rotation
  space := .threeD
  movement := .stationary
  faultBudget := 0
  faultsConsistent := by decide

/-- The **meanings of the assumptions** of the variant "Stationary, fair
scheduler, no orientation, no holes" of the family `leader-election-amoebots`:
one value file per assumption its assembler reads (the split of the engine by
assumption, `scripts/matter_assumption_files.json`, 13 Nov 2026). -/
def parts_self_stabilising : Assemble.Matter.Amoebot.Parts where
  orientation := Assemble.Matter.Assumptions.Model.Orientation.None.meaning
  scheduler := Assemble.Matter.Assumptions.Model.Scheduler.Strong.meaning
  activation := Assemble.Matter.Assumptions.Family.ScatteringAmoebots.Activation.Adversarial.meaning
  memory := Assemble.Matter.Assumptions.Model.Memory.Constant.meaning
  shape := Assemble.Matter.Assumptions.Model.Shape.SimplyConnected.meaning
  connectivity := Assemble.Matter.Assumptions.Model.Connectivity.Connected.meaning
  movement := Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement.Stationary.meaning
  goal := Assemble.Matter.Assumptions.Goal.LeaderElectionAmoebots.meaning

/-- The **model** of the variant "Stationary, fair scheduler, no orientation,
no holes" of the family `leader-election-amoebots`: the particles elect a
leader ([Derakhshandeh2015Leader]), scored by the number of **rounds**.

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Chalopin2025SelfStab] and their Lean reading** (hub task
274, ruling of 25 Nov 2026).

Space: the triangular lattice (§2 p. 6): match; the labels `space := .threeD`,
`mechanism := .rotation` are not read (matter finding 0, hub task 131).

Start: one stationary particle per occupied node of a simply connected
configuration (§2 p. 6; Thm 2 p. 13): `Shape/SimplyConnected`,
`Connectivity/Connected`; expanded starts also admitted (E3).

Agents: anonymous, constant-sized registers with "arbitrary initial contents"
(§2 pp. 6-7); a particle reads its neighbours' registers, writes only its own,
and knows the neighbours' reverse port labels: the uniform program with
`Memory/Constant`, started at `p.init` (S1); no neighbour reads or reverse
ports (E1).

Orientation: fixed consecutive local ports, no common orientation or chirality
(§2): `Orientation/None`; frames re-chosen every round (E2).

Scheduler: Gouda fair (§2 p. 7: on recurrence of a configuration every allowed
successor recurs), sequential, extended to the concurrent fair scheduler by
Remark 1 (p. 7): `Scheduler/Strong` = per-particle fair `IsSequential`, a
different and larger set of runs (S2); §6 (p. 22) shows failure under an
unfair schedule.

Movement: stationary (§2 p. 6): `Movement/Stationary`; faithful.

Time: Thm 2 is qualitative (eventual convergence); the generated
`Bound.finite` matches its strength.

Goal: silent convergence (p. 7) to a configuration where no rule applies,
R1-R4 hold and the induced orientation has a unique sink (Thm 2 p. 13): the
family goal, a leader flag in each particle's own state, without silence (E6).

Faults: arbitrary initial registers only, no ongoing faults:
`faultBudget := 0` matches the absence of ongoing faults; the arbitrary start
is S1.

NOT STATED: the row [Chalopin2025SelfStab] (result) and optimal moves
(reviewed table `RESULT_NOT_STATED` of `scripts/formalize.py` ): false over
this model by E1 (two-particle line, audit 274), and not faithful (S1, E1, S2,
E6); the moves row was stated on the time slot (contract M1 of hub task 275)
and is retired (hub task 151); restated after hub task 144 and hub task 1376
(or its sibling planned task on self-stabilising starts and Gouda fairness).
Optimality of time: unknown, no declaration.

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
per-variant goal of Survey/LeaderElectionAmoebots/Goal.lean.

Engine readings (hub task 274; E1-E6 of hub task 272 cited): R1 (matter
finding 2), no random runs: the axis `algorithm = randomized` is recorded but
not read, so expected and w.h.p. bounds cannot be stated (planned: hub task
143). S1, every particle starts at the uniform `p.init`
(Assemble/Matter/Amoebot/Base.lean), so self-stabilisation from arbitrary
registers cannot be stated. S2, the schedulers are per-particle fair
`IsSequential`; Gouda fairness (successor coverage of recurrent
configurations) is not available. C1, no crash-recovery events: NOT FORMALISED
(no task). Regression example for hub task 144: the two-particle line with
frames a half-turn apart refutes every stationary model here only by E1; after
E1 is fixed it must no longer do so. The activation part
`Family/ScatteringAmoebots/Activation/Adversarial` of all three models is a
scattering-family file whose meaning is the plain run (no effect).

Source runtime (hub task #2984): `Assemble/Matter/SelfStabRuntime.lean` reads
S1 (arbitrary registers `↥S → R` over a finite `R`, `admitted_conc` ), E1 for
this variant (one-hop register reads with reverse ports, `obs`; its register
entries equal the hub task 144 view by `obs_snd_eq_objectView`, the reverse
ports come from `revPort` ), E2 (frames fixed per world), E3 (contracted, one
particle per node of a connected support with connected complement), S2
(concurrent and sequential Gouda fairness on configurations, `GoudaFair`;
Remark 1 transfer `solvesConc_of_solvesSeq` ) and E6
(`VariantGoals.SelfStab.Goal`, `goalAt_iff` ). This generated model is not
used by the runtime and keeps S1, E1-E3, S2, E6. `SelfStabRuntime.Thm2Reading`
is a one-hop reading, STATED ONLY, not the paper's Theorem 2 and not wired to
the row: Algorithm 1 and its triangle view (§2 pp. 9-10, Lemma 2) are not
bound. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/matter_assumption_files.json` );
-- it is the model `assembleT axes_self_stabilising familyGoal` of the old engine
-- (`Assemble/Matter/SplitCheckVariants.lean`).
noncomputable def model_self_stabilising : Model :=
  Assemble.Matter.Amoebot.assembleT axes_self_stabilising familyGoal parts_self_stabilising

/-- The team belongs to the instance. -/
theorem model_self_stabilising_teamAt (u : model_self_stabilising.Algo) (w : model_self_stabilising.World) :
    model_self_stabilising.teamAt u w = model_self_stabilising.team w := by
  exact Assemble.Matter.Amoebot.assembleT_teamAt _ _ u w

end MobilityMatters.Survey.LeaderElectionAmoebots.Models
