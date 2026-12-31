module

public import MobilityMatters.Assemble.GraphRobots.Core
public import MobilityMatters.Assemble.LuminousRingCrash
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `ring_fsync_perpetual_crash` of the family `exploration-luminous`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphRobots

/-- The **axes** of the variant "Rings, FSYNC, perpetual, up to $f$ crashes"
of the family `exploration-luminous`, as the survey records them:
`direction = undirected`, `dynamics = static`, `faults = crash`,
`goal = perpetual`, `memory = lights`, `network = ring`, `scheduler = fsync`.
The axes the variant does not record are the defaults of the family. The
**crash budget** of the variant is `f = 1`: the number of robots that may
crash is a parameter of the variant and not of the instance. The **start
policy** is `designated` (S5). -/
def axes_ring_fsync_perpetual_crash : GraphRobotAxes where
  scheduler := .fsync
  memory := .both
  visibility := .phi1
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

/-- The **goal** of the variant "Rings, FSYNC, perpetual, up to $f$ crashes"
of the family `exploration-luminous`: the robots explore the graph, and either
stop for good or keep exploring it for ever ([Ooshita2022Ring]). -/
def goal_ring_fsync_perpetual_crash : GraphRobotGoal where
  family := .explorationLuminous
  goal := .perpetual
  measure := .robotsAndColours

/-- The **model** of the variant "Rings, FSYNC, perpetual, up to $f$ crashes"
of the family `exploration-luminous`: the robots explore the graph, and either
stop for good or keep exploring it for ever ([Ooshita2022Ring]).

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Ooshita2024Crash] and [Ooshita2025Colors] and their Lean
reading** (hub task 249, ruling of 22 Nov 2026; PDF pages): [Ooshita2024Crash]
§2.1 p. 12:4, Def. 1 p. 12:5, Thm 10 p. 12:11; [Ooshita2025Colors] Table I p.
2, Def. 1 and "n ≥ 3" p. 3, Thm 3 p. 6.

Crashes: "A robot can crash between two consecutive phases … If a robot
crashes, the robot neither changes its color nor its position after it
crashes. Even after robot r crashes, other robots still observe r and the
color of r" ([Ooshita2024Crash] §2.1 p. 12:4): `CrashExec`
(`Assemble/LuminousRingCrash.lean`), at most f crashes, a crash between
Compute and Move gives the new colour without the move (`late`): FAITHFUL. The
rest is the model of [Ooshita2022Ring] (variant `ring-fsync-perpetual` ):
every ring with n ≥ 3, lights only, n unknown, φ = 1, no chirality, FSYNC,
designated start.

Goal (D3): `ExploresPerpetuallyLive`, every node visited infinitely often by a
robot that has not crashed, is [Ooshita2025Colors] Definition 1 (p. 3, "by at
least one non-crashed robot"); Definition 1 of [Ooshita2024Crash] (p. 12:5)
counts any robot, a weaker goal. The result rows are therefore at least as
strong as [Ooshita2024Crash] Thm 10 and equal to [Ooshita2025Colors]; nothing
is weakened.

Budget (D2): the variant fixes f = 1 (`crashes := 1`); the rows are the f = 1
instances of theorems that hold for every f. The f-indexed rows (the lower
bound f + 2 on robots, [Ooshita2024Crash] Thm 2, and the robot optimality) are
those of hub task 42 (`Assemble/LuminousRingCrashBudget.lean`, on n ≥ 4).

Range (D4): Thm 10 (p. 12:11) is for "rings with n ≥ 4" (φ = 1, §3.2 p. 12:7);
the model admits n = 3 and the row is proved there too (`RingCrashAlg1`, rule
`triR` ), beyond the source. [Ooshita2025Colors] assumes n ≥ 3 (p. 3) and φ =
1: its three rows (6f + 3 robots, 1 colour; 4f + 2, 2; 2f + 2, O(log f), Table
I p. 2; the colour bound 2⌊log2(f + 1)⌋ of Thm 3 p. 6) are FAITHFUL at f = 1,
where O(log f) reads as a constant bound.

Axes not read: `memory := .both` and `exclusivity := .towers` (the axes above)
are labels of the survey's axes; the paper model gives a robot only its light
and does not read them. -/
-- This variant is assembled on the paper's model with crashes
-- (`Assemble/LuminousRingCrash.lean`): the graph-robots model tells a robot `n`
-- and writes its view in a frame of the ring; the survey's robots have only
-- their light, do not know `n`, and see the paper's view; a robot may crash
-- between Compute and Move.
noncomputable def model_ring_fsync_perpetual_crash : Model :=
  Assemble.LuminousRingCrash.assemblePerpetual

end MobilityMatters.Survey.ExplorationLuminous.Models
