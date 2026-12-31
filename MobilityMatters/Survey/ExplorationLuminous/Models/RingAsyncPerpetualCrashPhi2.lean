module

public import MobilityMatters.Assemble.GraphRobots.Core
public import MobilityMatters.Assemble.LuminousRingAsyncCrash
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `ring_async_perpetual_crash_phi2` of the family `exploration-luminous`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphRobots

/-- The **axes** of the variant "Rings, ASYNC, perpetual, up to $f$ crashes,
$\\varphi \\ge 2$" of the family `exploration-luminous`, as the survey records
them: `direction = undirected`, `dynamics = static`, `faults = crash`,
`goal = perpetual`, `memory = lights`, `network = ring`, `scheduler = async`,
`visibility = phi-2`. The axes the variant does not record are the defaults of
the family. The **crash budget** of the variant is `f = 1`: the number of
robots that may crash is a parameter of the variant and not of the instance.
The **start policy** is `designated` (S5). -/
def axes_ring_async_perpetual_crash_phi2 : GraphRobotAxes where
  scheduler := .async
  memory := .both
  visibility := .phi2
  planeVisibility := .unlimited
  chirality := .none
  frames := .none
  goal := .perpetual
  faults := .crash
  algorithm := .deterministic
  ids := .anonymous
  multiplicity := .strong
  exclusivity := .towers
  dynamics := .static
  direction := .undirected
  body := .point
  opacity := .transparent
  movement := .nonRigid
  topology := .ring
  crashes := 1
  start := .designated
  faultsConsistent := by decide

/-- The **goal** of the variant "Rings, ASYNC, perpetual, up to $f$ crashes,
$\\varphi \\ge 2$" of the family `exploration-luminous`: the robots explore
the graph, and either stop for good or keep exploring it for ever
([Ooshita2022Ring]). -/
def goal_ring_async_perpetual_crash_phi2 : GraphRobotGoal where
  family := .explorationLuminous
  goal := .perpetual
  measure := .robotsAndColours

/-- The **model** of the variant "Rings, ASYNC, perpetual, up to $f$ crashes,
$\\varphi \\ge 2$" of the family `exploration-luminous`: the robots explore
the graph, and either stop for good or keep exploring it for ever
([Ooshita2022Ring]).

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.

Paper assumptions ([Ooshita2024Crash] §2.1 p.12:3-12:5) and their Lean
reading: an undirected, unoriented ring C_n (no chirality); anonymous robots
with a light only and no other memory, which do not know n (`RingAlgo2`: the
rule reads the light and the view only); a designated initial configuration of
positions and colours (the paper's A' gives the robots of group g the colours
(g, c_i)); visibility phi = 2 (views of radius two, [Nagahama2023Ring]); the
model admits n >= 3, Theorem 11 needs n >= 5 for phi >= 2 and the result row
is stated on n >= 5; ASYNC executions of Look, Compute and Move, fair for the
robots that have not crashed (`CrashAsyncExec`); at most f = 1 crash, a
crashed robot stays on its node and stays visible; towers allowed (multisets
of colours in the view).

The goal reads Definition 1 of [Ooshita2025Colors] (every node is visited
infinitely often by a robot that has not crashed, `ExploresPerpLiveA` );
Definition 1 of [Ooshita2024Crash] counts any robot. The live-robot goal is
the stronger one, so the result row asks for at least what Theorem 11 of
[Ooshita2024Crash] gives; the paper's algorithm (f + 1 groups, one of them
without a crash) meets the stronger goal as well.

The variant's budget f is fixed at 1 (the survey's axes record one model per
variant); the f-indexed models are `assembleAsyncF f` / `assemblePhi2F f` (hub
task #42). Rebased from the graph-robots ring model by hub task #247 (engine
finding GR-ring: that model told the robots n, started every robot with one
colour and admitted n = 2). -/
-- This variant is assembled on the paper's model with crashes and its ASYNC
-- executions, with the variant's budget f = 1
-- (`Assemble/LuminousRingAsyncCrash.lean`): the graph-robots ring model told a
-- robot `n`, started every robot with one colour and admitted the ring of two
-- nodes (engine finding GR-ring); the survey's robots have only their light, do
-- not know `n`, start in a designated configuration of positions and colours,
-- and the rings have n >= 3 nodes.
noncomputable def model_ring_async_perpetual_crash_phi2 : Model :=
  Assemble.LuminousRingAsyncCrash.assemblePhi2F 1

end MobilityMatters.Survey.ExplorationLuminous.Models
