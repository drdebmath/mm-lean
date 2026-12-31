module

public import MobilityMatters.Assemble.GraphRobots.Core
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.RingWholeView
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Scheduler.Async
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Chirality.None
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Exclusivity.Towers
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Start.TowerFree
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Multiplicity.Strong
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Goal.ObliviousExploration.Terminating
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `ring` of the family `oblivious-exploration`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.ObliviousExploration.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphRobots

/-- The **axes** of the variant "Rings, ASYNC, terminating" of the family
`oblivious-exploration`, as the survey records them:
`algorithm = deterministic`, `direction = undirected`, `dynamics = static`,
`goal = terminating`, `scheduler = async`, `topology = ring`. The axes the
variant does not record are the defaults of the family. The **crash budget**
of the variant is `f = 0`: the number of robots that may crash is a parameter
of the variant and not of the instance. The **start policy** is `towerFree`
(S5). -/
def axes_ring : GraphRobotAxes where
  scheduler := .async
  memory := .none
  visibility := .phi1
  planeVisibility := .unlimited
  chirality := .none
  frames := .none
  goal := .terminating
  topology := .ring
  faults := .none
  algorithm := .deterministic
  ids := .anonymous
  multiplicity := .strong
  exclusivity := .towers
  dynamics := .static
  direction := .undirected
  body := .point
  opacity := .transparent
  movement := .nonRigid
  crashes := 0
  start := .towerFree
  faultsConsistent := by decide

/-- The **goal** of the variant "Rings, ASYNC, terminating" of the family
`oblivious-exploration`: the oblivious robots visit every node of the ring and
then stop for good: from some round on the configuration never changes
(`TerminatingGoal`; [Flocchini2013Ring] OPODIS pdf p.3; [Lamani2010Ring] pdf
pp.3-4). -/
def goal_ring : GraphRobotGoal where
  family := .obliviousExploration
  goal := .terminating
  measure := .robotsAndMoves

/-- The **meanings of the assumptions** of the variant "Rings, ASYNC,
terminating" of the family `oblivious-exploration`: one value file per
assumption its topology reads (the split of the engine by assumption,
`scripts/graphrobot_assumption_files.json`, 13 Nov 2026). -/
def parts_ring : Assemble.GraphRobots.Assumptions.Model.Topology.RingWholeView.Parts where
  scheduler := Assemble.GraphRobots.Assumptions.Family.Scheduler.Async.meaning
  chirality := Assemble.GraphRobots.Assumptions.Family.Chirality.None.meaning
  exclusivity := Assemble.GraphRobots.Assumptions.Engine.Exclusivity.Towers.meaning
  faults := Assemble.GraphRobots.Assumptions.Model.Faults.None.meaning
  crashes := 0
  start := Assemble.GraphRobots.Assumptions.Engine.Start.TowerFree.meaning
  multiplicity := Assemble.GraphRobots.Assumptions.Engine.Multiplicity.Strong.meaning
  goal := Assemble.GraphRobots.Assumptions.Family.Goal.ObliviousExploration.Terminating.meaning

/-- The **model** of the variant "Rings, ASYNC, terminating" of the family
`oblivious-exploration`: the oblivious robots visit every node of the ring and
then stop for good: from some round on the configuration never changes
(`TerminatingGoal`; [Flocchini2013Ring] OPODIS pdf p.3; [Lamani2010Ring] pdf
pp.3-4).

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Flocchini2013Ring], [Lamani2010Ring] and
[Devismes2013Probabilistic] and their Lean reading** (hub task 297, ruling of
22 Nov 2026). Pages are pdf pages. [Flocchini2013Ring] is cited in the
survey's numbering (Algorithmica 65(3), 2013: Lemma 2.1 p.8, Thm 3.4 p.19, Thm
4.1 p.20) beside the OPODIS 2007 one (Lemma 1 p.7, Theorem 2 p.13, Theorem 3
p.14).

Ring: n ≥ 3 nodes, anonymous and unoriented, 0 < k < n robots (OPODIS p.7, "we
always assume that k < n"): `ObliviousRingInstance` (`RingWholeView/Base.lean`
l. 27) and the admission `0 < k < n`. Robots anonymous, uniform, oblivious:
`memory := .none`, `ids := .anonymous`.

Knowledge (declared deviation): the survey says the robots do not know n; the
program's `compute` receives n (`RingWholeView/Base.lean` l. 55, engine
finding GR-ring). Every source impossibility is per n, and the upper rows are
restated per (n, k).

View: the whole ring with multiplicities, read in an orientation the adversary
chooses per robot and round, the adversary also choosing the edge of a
symmetric robot (OPODIS pp.6-7; [Lamani2010Ring] p.4). Multiplicity (declared
deviation): the sources use weak multiplicity detection (OPODIS p.6;
[Lamani2010Ring] p.4), the model strong (`multiplicity := .strong`): the upper
rows are implied by `MultiplicityBridge.task_upgrade` of `GeneratedRing.lean`,
and Lemma 2.1 is proved natively.

Scheduler: the sources' algorithms run in CORDA with stale views (OPODIS p.6;
[Lamani2010Ring] p.4); `scheduler := .async` is fair atomic rounds (engine
finding GR-async), so the algorithms are admitted, and the impossibilities,
proved against synchronous or ATOM adversaries (Lemma 2.1; [Lamani2010Ring]
Lemma 1; [Devismes2013Probabilistic] Cor. 2, SSYNC), transfer. Four robots on
the odd rings in CORDA (open question 0) is NOT STATED.

Start: every configuration without towers, chosen by the adversary (OPODIS
p.7; [Lamani2010Ring] p.4): `start := .towerFree`; towers may form during the
run (`exclusivity := .towers`), as the algorithms need.

Goal: every node visited and every robot idle forever, `TerminatingGoal` of
`Survey/ObliviousExploration/Goal.lean`. Measures: agents is the team; the
model has no move measure (its time is 0), so the move rows of
[Lamani2010Ring] are NOT STATED; a follow-up adds moves to
`RingWholeView.assemble`. A program has one fixed team, so the rows per ring
size are stated per (n, k), with `TeamSolvesAt` of
`Formalization/RingSizeClasses.lean`. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/graphrobot_assumption_files.json`
-- ); it is the model `assemble axes_ring goal_ring` of the old engine
-- (`Assemble/GraphRobots/SplitCheckVariants.lean`).
noncomputable def model_ring : Model :=
  Assemble.GraphRobots.Assumptions.Model.Topology.RingWholeView.assemble
    axes_ring goal_ring parts_ring

end MobilityMatters.Survey.ObliviousExploration.Models
