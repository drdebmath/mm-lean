module

public import MobilityMatters.Common.Goals
public import MobilityMatters.Common.Memory
public import MobilityMatters.Common.Round
public import MobilityMatters.Problems.Exploration

@[expose] public section

/-!
**How to read "PENDING" in this file.**  The notes below were written together with the
goal of the family, before its models.  An entry marked PENDING was missing at that
time and may exist now.  The current models of the family are in
`MobilityMatters/Survey/ExplorationLuminous/Models.lean`.
-/

/-!
# Exploration by luminous robots: the goal of the family

The survey's family `exploration-luminous` has 29 variants.  They differ in the
values of eight axes -- the **network** (a ring, a finite grid, a torus), the
**goal** (`terminating`, `perpetual`, `both`), the **memory** (a full light, or no
light at all), the **scheduler** (FSYNC, ASYNC), the **visibility** (the range
`phi` of a robot's Look), the **chirality** (whether the robots agree on the
direction in which the graph is traversed), the **dynamics**, the **direction** and
the **faults** -- but they all ask the *same kind of thing* of the robots: visit
every node of the graph, and then either stop for good or keep visiting.

This file states that goal **once**, for the whole family, on top of the two layers
that every model of the survey shares:

* `MobilityMatters.Common.Goals` gives the temporal vocabulary: `Exploration`,
  `PerpetualExploration`, `TerminatingExploration` and `BothGoals`;
* `MobilityMatters.Common.Round` gives the **Look–Compute–Move engine**: a `System`
  (the positions, the **lights** -- the colours -- the **views**, the actions and the
  adversary's per-round choices), an `Algorithm` (the program every robot runs, with
  its internal state), a `Configuration` and an `Execution`.

The survey's own **specification** of the goals is in
`MobilityMatters.Problems.Exploration`, tagged `-- problem: exploration-luminous`:
`Problems.TerminatingExploration`, `Problems.PerpetualExploration` and
`Problems.BothGoals`.  This file does not restate them -- it *reads* them on the
configurations of the engine, which is the point: the specification says what must
happen to the robots, the engine says how the robots are run.

**The goal of the family, one definition per value of the goal axis.**

| value of the goal axis | the goal | the specification it reads |
| --- | --- | --- |
| `terminating` | `TerminatingGoal` | `Problems.TerminatingExploration` |
| `perpetual` | `PerpetualGoal` | `Problems.PerpetualExploration` |
| `both` | `BothGoal` | `Problems.BothGoals` |

The variants with `faults = crash` need one more reading: a crashed robot stays
visible -- it is a landmark for the others -- but it must not count towards the
goal, since a crashed robot that stands still would otherwise "visit" its node for
ever.  That reading is `PerpetualGoalWithCrashes`.

**The measures of the family** are the number of robots `k` and the number of
colours `c` of the light (`c = 1` is the model of *oblivious* robots): `numRobots`
here, and the general measure `Common.colours` of `Common/Memory.lean` for the
colours.

## The variants, and the Lean component of each assumption

The table below is the state of the formalisation, variant by variant.  The third
column gives, for every assumption the survey records for that variant, the Lean
definition that carries it; **PENDING** means that the component is not usable yet
and names the file of the layer it will come from.  The *model* of a variant -- the
`Formalization.Model` that the obligations of `Claims.exploration_luminous` are
stated over -- is PENDING in `Survey/ExplorationLuminous/<variant>.lean`, and the
system of luminous robots on graphs (the `phi`-hop views, the towers, the light
model) is PENDING in `Graphs/Robots.lean`, where the components it will use --
`Graphs.Robots.robotSystem`, `Graphs.Robots.hopView`, `Graphs.Robots.Chirality` --
are already named.

| variant | its assumptions (from the data) | the Lean component of each |
| --- | --- | --- |
| `ring-fsync-perpetual` | dynamics = static; direction = undirected; network = ring; goal = perpetual; memory = lights; scheduler = fsync; faults = none | dynamics: `Graphs.Dynamics.Static`; direction: `Graphs.Dynamics.Undirected`; network: `Graphs.Dynamics.IsRing`; goal: `Problems.PerpetualExploration` (read as `PerpetualGoal`); memory: `Common.Memory.IsLUMIModel` (`Plane.LUMI`); scheduler: `Schedule.IsFSync`; faults: `Common.Faults.NoFaults`; model: PENDING `Survey/ExplorationLuminous/ring-fsync-perpetual.lean`, on `Graphs.Robots.robotSystem` (PENDING `Graphs/Robots.lean`) |
| `ring-fsync-stop` | dynamics = static; direction = undirected; network = ring; goal = terminating; memory = lights; scheduler = fsync; faults = none | dynamics: `Graphs.Dynamics.Static`; direction: `Graphs.Dynamics.Undirected`; network: `Graphs.Dynamics.IsRing`; goal: `Problems.TerminatingExploration` (read as `TerminatingGoal`); memory: `Common.Memory.IsLUMIModel` (`Plane.LUMI`); scheduler: `Schedule.IsFSync`; faults: `Common.Faults.NoFaults`; model: PENDING `Survey/ExplorationLuminous/ring-fsync-stop.lean`, on `Graphs.Robots.robotSystem` (PENDING `Graphs/Robots.lean`) |
| `ring-async-perpetual` | dynamics = static; direction = undirected; network = ring; goal = perpetual; memory = lights; scheduler = async; faults = none | dynamics: `Graphs.Dynamics.Static`; direction: `Graphs.Dynamics.Undirected`; network: `Graphs.Dynamics.IsRing`; goal: `Problems.PerpetualExploration` (read as `PerpetualGoal`); memory: `Common.Memory.IsLUMIModel` (`Plane.LUMI`); scheduler: `Schedule.IsAsync`; faults: `Common.Faults.NoFaults`; model: PENDING `Survey/ExplorationLuminous/ring-async-perpetual.lean`, on `Graphs.Robots.robotSystem` (PENDING `Graphs/Robots.lean`) |
| `ring-async-stop` | dynamics = static; direction = undirected; network = ring; goal = terminating; memory = lights; scheduler = async; faults = none | dynamics: `Graphs.Dynamics.Static`; direction: `Graphs.Dynamics.Undirected`; network: `Graphs.Dynamics.IsRing`; goal: `Problems.TerminatingExploration` (read as `TerminatingGoal`); memory: `Common.Memory.IsLUMIModel` (`Plane.LUMI`); scheduler: `Schedule.IsAsync`; faults: `Common.Faults.NoFaults`; model: PENDING `Survey/ExplorationLuminous/ring-async-stop.lean`, on `Graphs.Robots.robotSystem` (PENDING `Graphs/Robots.lean`) |
| `ring-async-perpetual-phi2` | dynamics = static; direction = undirected; network = ring; goal = perpetual; memory = lights; scheduler = async; visibility = phi-2; faults = none | dynamics: `Graphs.Dynamics.Static`; direction: `Graphs.Dynamics.Undirected`; network: `Graphs.Dynamics.IsRing`; goal: `Problems.PerpetualExploration` (read as `PerpetualGoal`); memory: `Common.Memory.IsLUMIModel` (`Plane.LUMI`); scheduler: `Schedule.IsAsync`; visibility: `Problems.ballView` (phi = 2), `Graphs.Robots.hopView` (PENDING `Graphs/Robots.lean`); faults: `Common.Faults.NoFaults`; model: PENDING `Survey/ExplorationLuminous/ring-async-perpetual-phi2.lean`, on `Graphs.Robots.robotSystem` (PENDING `Graphs/Robots.lean`) |
| `ring-fsync-perpetual-crash` | dynamics = static; direction = undirected; network = ring; goal = perpetual; memory = lights; scheduler = fsync; faults = crash | dynamics: `Graphs.Dynamics.Static`; direction: `Graphs.Dynamics.Undirected`; network: `Graphs.Dynamics.IsRing`; goal: `Problems.PerpetualExploration` (read as `PerpetualGoal`); memory: `Common.Memory.IsLUMIModel` (`Plane.LUMI`); scheduler: `Schedule.IsFSync`; faults: `Common.Faults.CrashFaults`, read as `PerpetualGoalWithCrashes`; model: PENDING `Survey/ExplorationLuminous/ring-fsync-perpetual-crash.lean`, on `Graphs.Robots.robotSystem` (PENDING `Graphs/Robots.lean`) |
| `ring-async-perpetual-crash` | dynamics = static; direction = undirected; network = ring; goal = perpetual; memory = lights; scheduler = async; faults = crash | dynamics: `Graphs.Dynamics.Static`; direction: `Graphs.Dynamics.Undirected`; network: `Graphs.Dynamics.IsRing`; goal: `Problems.PerpetualExploration` (read as `PerpetualGoal`); memory: `Common.Memory.IsLUMIModel` (`Plane.LUMI`); scheduler: `Schedule.IsAsync`; faults: `Common.Faults.CrashFaults`, read as `PerpetualGoalWithCrashes`; model: PENDING `Survey/ExplorationLuminous/ring-async-perpetual-crash.lean`, on `Graphs.Robots.robotSystem` (PENDING `Graphs/Robots.lean`) |
| `ring-async-perpetual-crash-phi2` | dynamics = static; direction = undirected; network = ring; goal = perpetual; memory = lights; scheduler = async; visibility = phi-2; faults = crash | dynamics: `Graphs.Dynamics.Static`; direction: `Graphs.Dynamics.Undirected`; network: `Graphs.Dynamics.IsRing`; goal: `Problems.PerpetualExploration` (read as `PerpetualGoal`); memory: `Common.Memory.IsLUMIModel` (`Plane.LUMI`); scheduler: `Schedule.IsAsync`; visibility: `Problems.ballView` (phi = 2), `Graphs.Robots.hopView` (PENDING `Graphs/Robots.lean`); faults: `Common.Faults.CrashFaults`, read as `PerpetualGoalWithCrashes`; model: PENDING `Survey/ExplorationLuminous/ring-async-perpetual-crash-phi2.lean`, on `Graphs.Robots.robotSystem` (PENDING `Graphs/Robots.lean`) |
| `ring-oblivious-fsync-stop` | dynamics = static; direction = undirected; network = ring; goal = terminating; memory = oblivious; scheduler = fsync; faults = none | dynamics: `Graphs.Dynamics.Static`; direction: `Graphs.Dynamics.Undirected`; network: `Graphs.Dynamics.IsRing`; goal: `Problems.TerminatingExploration` (read as `TerminatingGoal`); memory: `Common.Memory.IsObliviousModel` (`Plane.OBLOT`); scheduler: `Schedule.IsFSync`; faults: `Common.Faults.NoFaults`; model: PENDING `Survey/ExplorationLuminous/ring-oblivious-fsync-stop.lean`, on `Graphs.Robots.robotSystem` (PENDING `Graphs/Robots.lean`) |
| `ring-oblivious-async-stop` | dynamics = static; direction = undirected; network = ring; goal = terminating; memory = oblivious; scheduler = async; faults = none | dynamics: `Graphs.Dynamics.Static`; direction: `Graphs.Dynamics.Undirected`; network: `Graphs.Dynamics.IsRing`; goal: `Problems.TerminatingExploration` (read as `TerminatingGoal`); memory: `Common.Memory.IsObliviousModel` (`Plane.OBLOT`); scheduler: `Schedule.IsAsync`; faults: `Common.Faults.NoFaults`; model: PENDING `Survey/ExplorationLuminous/ring-oblivious-async-stop.lean`, on `Graphs.Robots.robotSystem` (PENDING `Graphs/Robots.lean`) |
| `grid-fsync-perpetual-chirality` | dynamics = static; direction = undirected; network = grid; goal = perpetual; memory = lights; scheduler = fsync; chirality = common; faults = none | dynamics: `Graphs.Dynamics.Static`; direction: `Graphs.Dynamics.Undirected`; network: `Graphs.Dynamics.IsGrid`; goal: `Problems.PerpetualExploration` (read as `PerpetualGoal`); memory: `Common.Memory.IsLUMIModel` (`Plane.LUMI`); scheduler: `Schedule.IsFSync`; chirality: `Problems.snapshotUpTo_subgroup`, `Graphs.Robots.RingChirality.Allowed` (PENDING `Graphs/Robots.lean`); faults: `Common.Faults.NoFaults`; model: PENDING `Survey/ExplorationLuminous/grid-fsync-perpetual-chirality.lean`, on `Graphs.Robots.robotSystem` (PENDING `Graphs/Robots.lean`) |
| `grid-fsync-perpetual-chirality-phi2` | dynamics = static; direction = undirected; network = grid; goal = perpetual; memory = lights; scheduler = fsync; visibility = phi-2; chirality = common; faults = none | dynamics: `Graphs.Dynamics.Static`; direction: `Graphs.Dynamics.Undirected`; network: `Graphs.Dynamics.IsGrid`; goal: `Problems.PerpetualExploration` (read as `PerpetualGoal`); memory: `Common.Memory.IsLUMIModel` (`Plane.LUMI`); scheduler: `Schedule.IsFSync`; visibility: `Problems.ballView` (phi = 2), `Graphs.Robots.hopView` (PENDING `Graphs/Robots.lean`); chirality: `Problems.snapshotUpTo_subgroup`, `Graphs.Robots.RingChirality.Allowed` (PENDING `Graphs/Robots.lean`); faults: `Common.Faults.NoFaults`; model: PENDING `Survey/ExplorationLuminous/grid-fsync-perpetual-chirality-phi2.lean`, on `Graphs.Robots.robotSystem` (PENDING `Graphs/Robots.lean`) |
| `grid-fsync-perpetual` | dynamics = static; direction = undirected; network = grid; goal = perpetual; memory = lights; scheduler = fsync; faults = none | dynamics: `Graphs.Dynamics.Static`; direction: `Graphs.Dynamics.Undirected`; network: `Graphs.Dynamics.IsGrid`; goal: `Problems.PerpetualExploration` (read as `PerpetualGoal`); memory: `Common.Memory.IsLUMIModel` (`Plane.LUMI`); scheduler: `Schedule.IsFSync`; faults: `Common.Faults.NoFaults`; model: PENDING `Survey/ExplorationLuminous/grid-fsync-perpetual.lean`, on `Graphs.Robots.robotSystem` (PENDING `Graphs/Robots.lean`) |
| `grid-async-perpetual-chirality` | dynamics = static; direction = undirected; network = grid; goal = perpetual; memory = lights; scheduler = async; chirality = common; faults = none | dynamics: `Graphs.Dynamics.Static`; direction: `Graphs.Dynamics.Undirected`; network: `Graphs.Dynamics.IsGrid`; goal: `Problems.PerpetualExploration` (read as `PerpetualGoal`); memory: `Common.Memory.IsLUMIModel` (`Plane.LUMI`); scheduler: `Schedule.IsAsync`; chirality: `Problems.snapshotUpTo_subgroup`, `Graphs.Robots.RingChirality.Allowed` (PENDING `Graphs/Robots.lean`); faults: `Common.Faults.NoFaults`; model: PENDING `Survey/ExplorationLuminous/grid-async-perpetual-chirality.lean`, on `Graphs.Robots.robotSystem` (PENDING `Graphs/Robots.lean`) |
| `grid-async-perpetual-chirality-phi2` | dynamics = static; direction = undirected; network = grid; goal = perpetual; memory = lights; scheduler = async; visibility = phi-2; chirality = common; faults = none | dynamics: `Graphs.Dynamics.Static`; direction: `Graphs.Dynamics.Undirected`; network: `Graphs.Dynamics.IsGrid`; goal: `Problems.PerpetualExploration` (read as `PerpetualGoal`); memory: `Common.Memory.IsLUMIModel` (`Plane.LUMI`); scheduler: `Schedule.IsAsync`; visibility: `Problems.ballView` (phi = 2), `Graphs.Robots.hopView` (PENDING `Graphs/Robots.lean`); chirality: `Problems.snapshotUpTo_subgroup`, `Graphs.Robots.RingChirality.Allowed` (PENDING `Graphs/Robots.lean`); faults: `Common.Faults.NoFaults`; model: PENDING `Survey/ExplorationLuminous/grid-async-perpetual-chirality-phi2.lean`, on `Graphs.Robots.robotSystem` (PENDING `Graphs/Robots.lean`) |
| `grid-async-perpetual-phi2` | dynamics = static; direction = undirected; network = grid; goal = perpetual; memory = lights; scheduler = async; visibility = phi-2; faults = none | dynamics: `Graphs.Dynamics.Static`; direction: `Graphs.Dynamics.Undirected`; network: `Graphs.Dynamics.IsGrid`; goal: `Problems.PerpetualExploration` (read as `PerpetualGoal`); memory: `Common.Memory.IsLUMIModel` (`Plane.LUMI`); scheduler: `Schedule.IsAsync`; visibility: `Problems.ballView` (phi = 2), `Graphs.Robots.hopView` (PENDING `Graphs/Robots.lean`); faults: `Common.Faults.NoFaults`; model: PENDING `Survey/ExplorationLuminous/grid-async-perpetual-phi2.lean`, on `Graphs.Robots.robotSystem` (PENDING `Graphs/Robots.lean`) |
| `grid-async-perpetual-phi3` | dynamics = static; direction = undirected; network = grid; goal = perpetual; memory = lights; scheduler = async; visibility = phi-3; faults = none | dynamics: `Graphs.Dynamics.Static`; direction: `Graphs.Dynamics.Undirected`; network: `Graphs.Dynamics.IsGrid`; goal: `Problems.PerpetualExploration` (read as `PerpetualGoal`); memory: `Common.Memory.IsLUMIModel` (`Plane.LUMI`); scheduler: `Schedule.IsAsync`; visibility: `Problems.ballView` (phi = 3), `Graphs.Robots.hopView` (PENDING `Graphs/Robots.lean`); faults: `Common.Faults.NoFaults`; model: PENDING `Survey/ExplorationLuminous/grid-async-perpetual-phi3.lean`, on `Graphs.Robots.robotSystem` (PENDING `Graphs/Robots.lean`) |
| `grid-fsync-stop-chirality` | dynamics = static; direction = undirected; network = grid; goal = terminating; memory = lights; scheduler = fsync; chirality = common; faults = none | dynamics: `Graphs.Dynamics.Static`; direction: `Graphs.Dynamics.Undirected`; network: `Graphs.Dynamics.IsGrid`; goal: `Problems.TerminatingExploration` (read as `TerminatingGoal`); memory: `Common.Memory.IsLUMIModel` (`Plane.LUMI`); scheduler: `Schedule.IsFSync`; chirality: `Problems.snapshotUpTo_subgroup`, `Graphs.Robots.RingChirality.Allowed` (PENDING `Graphs/Robots.lean`); faults: `Common.Faults.NoFaults`; model: PENDING `Survey/ExplorationLuminous/grid-fsync-stop-chirality.lean`, on `Graphs.Robots.robotSystem` (PENDING `Graphs/Robots.lean`) |
| `grid-fsync-stop` | dynamics = static; direction = undirected; network = grid; goal = terminating; memory = lights; scheduler = fsync; faults = none | dynamics: `Graphs.Dynamics.Static`; direction: `Graphs.Dynamics.Undirected`; network: `Graphs.Dynamics.IsGrid`; goal: `Problems.TerminatingExploration` (read as `TerminatingGoal`); memory: `Common.Memory.IsLUMIModel` (`Plane.LUMI`); scheduler: `Schedule.IsFSync`; faults: `Common.Faults.NoFaults`; model: PENDING `Survey/ExplorationLuminous/grid-fsync-stop.lean`, on `Graphs.Robots.robotSystem` (PENDING `Graphs/Robots.lean`) |
| `grid-fsync-stop-chirality-phi2` | dynamics = static; direction = undirected; network = grid; goal = terminating; memory = lights; scheduler = fsync; visibility = phi-2; chirality = common; faults = none | dynamics: `Graphs.Dynamics.Static`; direction: `Graphs.Dynamics.Undirected`; network: `Graphs.Dynamics.IsGrid`; goal: `Problems.TerminatingExploration` (read as `TerminatingGoal`); memory: `Common.Memory.IsLUMIModel` (`Plane.LUMI`); scheduler: `Schedule.IsFSync`; visibility: `Problems.ballView` (phi = 2), `Graphs.Robots.hopView` (PENDING `Graphs/Robots.lean`); chirality: `Problems.snapshotUpTo_subgroup`, `Graphs.Robots.RingChirality.Allowed` (PENDING `Graphs/Robots.lean`); faults: `Common.Faults.NoFaults`; model: PENDING `Survey/ExplorationLuminous/grid-fsync-stop-chirality-phi2.lean`, on `Graphs.Robots.robotSystem` (PENDING `Graphs/Robots.lean`) |
| `grid-fsync-stop-phi2` | dynamics = static; direction = undirected; network = grid; goal = terminating; memory = lights; scheduler = fsync; visibility = phi-2; faults = none | dynamics: `Graphs.Dynamics.Static`; direction: `Graphs.Dynamics.Undirected`; network: `Graphs.Dynamics.IsGrid`; goal: `Problems.TerminatingExploration` (read as `TerminatingGoal`); memory: `Common.Memory.IsLUMIModel` (`Plane.LUMI`); scheduler: `Schedule.IsFSync`; visibility: `Problems.ballView` (phi = 2), `Graphs.Robots.hopView` (PENDING `Graphs/Robots.lean`); faults: `Common.Faults.NoFaults`; model: PENDING `Survey/ExplorationLuminous/grid-fsync-stop-phi2.lean`, on `Graphs.Robots.robotSystem` (PENDING `Graphs/Robots.lean`) |
| `grid-async-stop-chirality` | dynamics = static; direction = undirected; network = grid; goal = terminating; memory = lights; scheduler = async; chirality = common; faults = none | dynamics: `Graphs.Dynamics.Static`; direction: `Graphs.Dynamics.Undirected`; network: `Graphs.Dynamics.IsGrid`; goal: `Problems.TerminatingExploration` (read as `TerminatingGoal`); memory: `Common.Memory.IsLUMIModel` (`Plane.LUMI`); scheduler: `Schedule.IsAsync`; chirality: `Problems.snapshotUpTo_subgroup`, `Graphs.Robots.RingChirality.Allowed` (PENDING `Graphs/Robots.lean`); faults: `Common.Faults.NoFaults`; model: PENDING `Survey/ExplorationLuminous/grid-async-stop-chirality.lean`, on `Graphs.Robots.robotSystem` (PENDING `Graphs/Robots.lean`) |
| `grid-async-stop` | dynamics = static; direction = undirected; network = grid; goal = terminating; memory = lights; scheduler = async; faults = none | dynamics: `Graphs.Dynamics.Static`; direction: `Graphs.Dynamics.Undirected`; network: `Graphs.Dynamics.IsGrid`; goal: `Problems.TerminatingExploration` (read as `TerminatingGoal`); memory: `Common.Memory.IsLUMIModel` (`Plane.LUMI`); scheduler: `Schedule.IsAsync`; faults: `Common.Faults.NoFaults`; model: PENDING `Survey/ExplorationLuminous/grid-async-stop.lean`, on `Graphs.Robots.robotSystem` (PENDING `Graphs/Robots.lean`) |
| `grid-async-stop-chirality-phi2` | dynamics = static; direction = undirected; network = grid; goal = terminating; memory = lights; scheduler = async; visibility = phi-2; chirality = common; faults = none | dynamics: `Graphs.Dynamics.Static`; direction: `Graphs.Dynamics.Undirected`; network: `Graphs.Dynamics.IsGrid`; goal: `Problems.TerminatingExploration` (read as `TerminatingGoal`); memory: `Common.Memory.IsLUMIModel` (`Plane.LUMI`); scheduler: `Schedule.IsAsync`; visibility: `Problems.ballView` (phi = 2), `Graphs.Robots.hopView` (PENDING `Graphs/Robots.lean`); chirality: `Problems.snapshotUpTo_subgroup`, `Graphs.Robots.RingChirality.Allowed` (PENDING `Graphs/Robots.lean`); faults: `Common.Faults.NoFaults`; model: PENDING `Survey/ExplorationLuminous/grid-async-stop-chirality-phi2.lean`, on `Graphs.Robots.robotSystem` (PENDING `Graphs/Robots.lean`) |
| `grid-async-stop-phi2` | dynamics = static; direction = undirected; network = grid; goal = terminating; memory = lights; scheduler = async; visibility = phi-2; faults = none | dynamics: `Graphs.Dynamics.Static`; direction: `Graphs.Dynamics.Undirected`; network: `Graphs.Dynamics.IsGrid`; goal: `Problems.TerminatingExploration` (read as `TerminatingGoal`); memory: `Common.Memory.IsLUMIModel` (`Plane.LUMI`); scheduler: `Schedule.IsAsync`; visibility: `Problems.ballView` (phi = 2), `Graphs.Robots.hopView` (PENDING `Graphs/Robots.lean`); faults: `Common.Faults.NoFaults`; model: PENDING `Survey/ExplorationLuminous/grid-async-stop-phi2.lean`, on `Graphs.Robots.robotSystem` (PENDING `Graphs/Robots.lean`) |
| `torus-fsync-perpetual-chirality` | dynamics = static; direction = undirected; network = torus; goal = perpetual; memory = lights; scheduler = fsync; chirality = common; faults = none | dynamics: `Graphs.Dynamics.Static`; direction: `Graphs.Dynamics.Undirected`; network: `Problems.IsTorus`; goal: `Problems.PerpetualExploration` (read as `PerpetualGoal`); memory: `Common.Memory.IsLUMIModel` (`Plane.LUMI`); scheduler: `Schedule.IsFSync`; chirality: `Problems.snapshotUpTo_subgroup`, `Graphs.Robots.RingChirality.Allowed` (PENDING `Graphs/Robots.lean`); faults: `Common.Faults.NoFaults`; model: PENDING `Survey/ExplorationLuminous/torus-fsync-perpetual-chirality.lean`, on `Graphs.Robots.robotSystem` (PENDING `Graphs/Robots.lean`) |
| `torus-fsync-perpetual` | dynamics = static; direction = undirected; network = torus; goal = perpetual; memory = lights; scheduler = fsync; faults = none | dynamics: `Graphs.Dynamics.Static`; direction: `Graphs.Dynamics.Undirected`; network: `Problems.IsTorus`; goal: `Problems.PerpetualExploration` (read as `PerpetualGoal`); memory: `Common.Memory.IsLUMIModel` (`Plane.LUMI`); scheduler: `Schedule.IsFSync`; faults: `Common.Faults.NoFaults`; model: PENDING `Survey/ExplorationLuminous/torus-fsync-perpetual.lean`, on `Graphs.Robots.robotSystem` (PENDING `Graphs/Robots.lean`) |
| `torus-fsync-perpetual-chirality-phi2` | dynamics = static; direction = undirected; network = torus; goal = perpetual; memory = lights; scheduler = fsync; visibility = phi-2; chirality = common; faults = none | dynamics: `Graphs.Dynamics.Static`; direction: `Graphs.Dynamics.Undirected`; network: `Problems.IsTorus`; goal: `Problems.PerpetualExploration` (read as `PerpetualGoal`); memory: `Common.Memory.IsLUMIModel` (`Plane.LUMI`); scheduler: `Schedule.IsFSync`; visibility: `Problems.ballView` (phi = 2), `Graphs.Robots.hopView` (PENDING `Graphs/Robots.lean`); chirality: `Problems.snapshotUpTo_subgroup`, `Graphs.Robots.RingChirality.Allowed` (PENDING `Graphs/Robots.lean`); faults: `Common.Faults.NoFaults`; model: PENDING `Survey/ExplorationLuminous/torus-fsync-perpetual-chirality-phi2.lean`, on `Graphs.Robots.robotSystem` (PENDING `Graphs/Robots.lean`) |
| `torus-fsync-perpetual-phi2` | dynamics = static; direction = undirected; network = torus; goal = perpetual; memory = lights; scheduler = fsync; visibility = phi-2; faults = none | dynamics: `Graphs.Dynamics.Static`; direction: `Graphs.Dynamics.Undirected`; network: `Problems.IsTorus`; goal: `Problems.PerpetualExploration` (read as `PerpetualGoal`); memory: `Common.Memory.IsLUMIModel` (`Plane.LUMI`); scheduler: `Schedule.IsFSync`; visibility: `Problems.ballView` (phi = 2), `Graphs.Robots.hopView` (PENDING `Graphs/Robots.lean`); faults: `Common.Faults.NoFaults`; model: PENDING `Survey/ExplorationLuminous/torus-fsync-perpetual-phi2.lean`, on `Graphs.Robots.robotSystem` (PENDING `Graphs/Robots.lean`) |
## What is proved here

* **The two readings agree.**  `TerminatingGoal_iff` and `PerpetualGoal_iff` say
  that the survey's specification, read on the configurations of the engine, is
  exactly the general temporal goal of `Common/Goals.lean`.  So a model of the
  family may use either.
* **The measures.**  `numRobots` is the number of robots `k`; the number of colours
  `c` is the general measure `Common.colours` of `Common/Memory.lean`, and
  `numColours_unit` and `numColours_bool` record that `c = 1` is the model of
  *oblivious* robots and `c = 2` the model of a light with two colours, as in
  [Ooshita2022Ring].
* **The goals are satisfiable and not vacuous.**  On the trivial instance -- one
  robot on the one-node graph, stopped -- all three goals hold
  (`terminatingGoal_trivial`, `perpetualGoal_trivial`, `bothGoal_trivial`); and
  each of them fails on a run that does not deserve it
  (`terminatingGoal_not_trivial`, `perpetualGoal_not_trivial`,
  `bothGoal_not_trivial`).
* **The two goals are incomparable.**  `terminating_ne_perpetual`: a run that
  visits every node and then stops is not a perpetual run, and a run that visits
  every node for ever is not a terminating one.  This is why the survey puts the
  two goals side by side on the goal axis, with the value `both` above them
  ([Ooshita2022Ring], §2.3; [Ilcinkas2019Exploration]).

The **models** of the variants -- the graphs, the `phi`-hop views, the towers, the
schedulers, the initial configurations -- are PENDING; so are the obligations of
`Claims.exploration_luminous`, which are stated over those models.

[Ooshita2022Ring]: https://arxiv.org/abs/1805.03965
[Ilcinkas2019Exploration]: https://hal.science/hal-02127691
[Flocchini2016Constant]: https://doi.org/10.1016/j.tcs.2016.01.025
[Ooshita2024Crash]: https://doi.org/10.4230/LIPIcs.OPODIS.2024.12
-/

namespace MobilityMatters.Survey.ExplorationLuminous

open MobilityMatters.Common

variable {ι : Type*} {sys : System ι} {S : Type*}

/-! ## The run of the engine, and the two readings of the goal -/

/-- A **run** of the Look–Compute–Move engine: the sequence of the configurations of
an execution, one configuration per round.  The goal of the family is a statement
about such a run. -/
abbrev Run (sys : System ι) (S : Type*) := ℕ → Configuration sys S

/-- The **node** a robot stands on in a configuration.  For a robot on a graph this
is a node of the graph. -/
def nodeOf (cfg : Configuration sys S) (r : ι) : sys.Pos := (cfg r).1.1

/-- The **colour** a robot shows in a configuration: the light it carries, which
every robot that sees its node reads. -/
def lightOf (cfg : Configuration sys S) (r : ι) : sys.Light := (cfg r).1.2

/-- The **nodes visited** in a configuration: a node is visited when some robot
stands on it.  A node with two robots on it (a *tower*) is visited as well, and so
is a node on which a crashed robot lies still. -/
def visitedIn (cfg : Configuration sys S) (v : sys.Pos) : Prop :=
  ∃ r, nodeOf cfg r = v

/-- A robot is **stopped** in a configuration when its internal state says so: `Stop`
is a predicate on the states of the algorithm.  A model of the family says which of
its states are the stopped ones; a robot in a stopped state never moves and never
changes its colour again. -/
def stoppedIn (Stop : S → Prop) (cfg : Configuration sys S) (r : ι) : Prop :=
  Stop (cfg r).2

/-! ## The goal of the family: one definition per value of the goal axis -/

-- problem: exploration-luminous
/-- **Terminating exploration** -- the `terminating` value of the survey's goal axis
for the family `exploration-luminous`: every node of the graph is visited by some
robot, and from some round on no robot is enabled.

This is the survey's specification `Problems.TerminatingExploration` read on the
configurations of the engine, with the robot `r` **enabled** in round `t` read as
"the robot is not stopped".  ([Ooshita2022Ring], §2.3, Definition 2: "every node is
visited at least once and there is a suffix of the execution in which no robot is
enabled".) -/
def TerminatingGoal (c : Run sys S) (Stop : S → Prop) : Prop :=
  Problems.TerminatingExploration (fun t r => nodeOf (c t) r)
    (fun t r => ¬ stoppedIn Stop (c t) r)

/-- **Perpetual exploration** -- the `perpetual` value of the goal axis: every node
is visited by some robot in arbitrarily late rounds, that is, infinitely often.

This is the survey's specification `Problems.PerpetualExploration` read on the
configurations of the engine.  ([Ooshita2022Ring], §2.3, Definition 1: "every node
is infinitely many times visited by some robot".) -/
def PerpetualGoal (c : Run sys S) : Prop :=
  Problems.PerpetualExploration (fun t r => nodeOf (c t) r)

/-- **Both goals** -- the `both` value of the goal axis: the terminating goal and
the perpetual goal are both to be met.

The survey allows the two goals to be met by two different algorithms; the
conjunction below is the shape the survey's data uses (`Problems.BothGoals`), and
at the level of a single run it says that this run meets the two goals at once. -/
def BothGoal (c : Run sys S) (Stop : S → Prop) : Prop :=
  Problems.BothGoals (TerminatingGoal c Stop) (PerpetualGoal c)

/-- **Perpetual exploration with crashes** -- the goal of the variants of the family
with `faults = crash`: every node is visited infinitely often by a robot that has
not crashed.

The crashed robots stay visible -- they are landmarks for the others -- but they
do not count towards the goal, since a crashed robot that lies still on a node
would otherwise "visit" that node for ever.  ([Ooshita2025Colors] Definition 1; Definition 1
of [Ooshita2024Crash] counts any robot, a weaker goal.) -/
def PerpetualGoalWithCrashes (c : Run sys S) (alive : ℕ → ι → Prop) : Prop :=
  ∀ v t, ∃ t' ≥ t, ∃ r, alive t' r ∧ nodeOf (c t') r = v

/-! ## The two readings agree -/

/-- The family's terminating goal **is** the general terminating goal of
`Common/Goals.lean`, read on the configurations of the engine: a node is visited
when some robot stands on it, and a robot is stopped when its state says so. -/
theorem TerminatingGoal_iff (c : Run sys S) (Stop : S → Prop) :
    TerminatingGoal c Stop ↔
      Goals.TerminatingExploration c visitedIn (fun cfg r => stoppedIn Stop cfg r) := by
  constructor
  · intro h
    rcases h with ⟨hexpl, hterm⟩
    refine ⟨?_, ?_⟩
    · intro v
      obtain ⟨t, r, ht⟩ := hexpl v
      exact ⟨t, ⟨r, ht⟩⟩
    · obtain ⟨T, hT⟩ := hterm
      refine ⟨T, ?_, trivial⟩
      intro t ht r
      exact not_not.mp (hT t ht r)
  · intro h
    rcases h with ⟨hexpl, hterm⟩
    refine ⟨?_, ?_⟩
    · intro v
      obtain ⟨t, ⟨r, ht⟩⟩ := hexpl v
      exact ⟨t, r, ht⟩
    · obtain ⟨T, hT, -⟩ := hterm
      refine ⟨T, ?_⟩
      intro t ht r
      exact not_not.mpr (hT t ht r)

/-- The family's perpetual goal **is** the general perpetual goal of
`Common/Goals.lean`, read on the configurations of the engine. -/
theorem PerpetualGoal_iff (c : Run sys S) :
    PerpetualGoal c ↔ Goals.PerpetualExploration c visitedIn := by
  constructor
  · intro h v t
    obtain ⟨t', ht', r, hr⟩ := h v t
    exact ⟨t', ht', ⟨r, hr⟩⟩
  · intro h v t
    obtain ⟨t', ht', ⟨r, hr⟩⟩ := h v t
    exact ⟨t', ht', r, hr⟩

/-- With no faults, the reading with crashes is the perpetual goal: every robot
counts, so the two readings agree.  This is the reading of the variants of the
family with `faults = none`. -/
theorem perpetualGoalWithCrashes_of_alive (c : Run sys S) (alive : ℕ → ι → Prop)
    (h : ∀ t r, alive t r) :
    PerpetualGoalWithCrashes c alive ↔ PerpetualGoal c := by
  constructor
  · intro hc v t
    obtain ⟨t', ht', r, halive, hr⟩ := hc v t
    exact ⟨t', ht', r, hr⟩
  · intro hc v t
    obtain ⟨t', ht', r, hr⟩ := hc v t
    exact ⟨t', ht', r, h t' r, hr⟩

/-! ## The measures of the family -/

/-- The **number of robots** of a system: how many robots it has.  This is the
measure `agents` of the survey, the number `k`.  (The number of *colours* is the
general one of `Common/Memory.lean`, `Common.colours`.) -/
def numRobots (ι : Type*) [Fintype ι] : ℕ := Fintype.card ι

/-- A system of `k` robots has `k` robots. -/
theorem numRobots_fin (k : ℕ) : numRobots (Fin k) = k := by simp [numRobots]

/-- **One colour is no usable light**: a light with a single colour is the model of
oblivious robots, the value `oblivious` of the survey's memory axis
([Flocchini2016Constant]).  This is the general measure `Common.colours` of
`Common/Memory.lean`. -/
theorem numColours_unit : Common.colours (L := Unit) = 1 := Common.colours_unit

/-- A light with two colours is the model of the rings of [Ooshita2022Ring]: the
green and the white light of their algorithms. -/
theorem numColours_bool : Common.colours (L := Bool) = 2 := by simp [Common.colours]

/-! ## A trivial instance: one robot on the one-node graph -/

/-- A **toy system** for the sanity lemmas: one robot on the one-node graph, with
a light of two colours.  The robot's Look returns the colour it shows -- the whole
of the view of a robot that sees the entire graph -- and its Move leaves it where
it is. -/
def oneNodeSystem : System (Fin 1) where
  Pos := Fin 1
  Light := Bool
  Snap := Bool
  Act := Unit
  Adv := Unit
  look := fun _ c i => (c i).2
  move := fun _ c i _ => (c i).1

/-- The **toy algorithm**: the internal state of the robot says whether it is still
working.  The robot never moves and never changes its colour, so the state is all
there is to it; `false` is the stopped state. -/
def oneNodeAlg : Algorithm oneNodeSystem Bool where
  init := false
  initLight := false
  compute := fun s snap => (s, snap, ())

/-- The toy system has **one robot** -- the number `k = 1` of the measures -- and a
light of **two colours**, the number `c = 2` of the rings of [Ooshita2022Ring]
(`numColours_bool`). -/
theorem numRobots_oneNodeSystem : numRobots (Fin 1) = 1 := numRobots_fin 1

/-- The **trivial execution**: the robot stands on the only node of the one-node
graph, stopped, for ever.  Every round is fully synchronous: the robot is the only
one, and it acts in every round. -/
def oneNodeExec : Execution oneNodeSystem oneNodeAlg where
  conf := fun _ i => (((⟨0, by omega⟩ : Fin 1), false), false)
  sched := fun _ => Set.univ
  adv := fun _ => ()
  step_eq := by
    intro t
    funext i
    simp [step, oneNodeSystem, oneNodeAlg, Set.mem_univ]

/-- The trivial execution is fully synchronous: the robot acts in every round. -/
theorem oneNodeExec_isFSync : ExecUnder Schedule.IsFSync oneNodeExec := by
  simp [ExecUnder, oneNodeExec, Schedule.IsFSync]

/-- A robot is **stopped** when its state says `false`: the toy algorithms use the
state `true` for a robot that is still working. -/
def stoppedState (s : Bool) : Prop := s = false

/-- The configurations of the trivial execution: the run of the family on the
one-node graph. -/
def oneNodeRun : Run oneNodeSystem Bool := oneNodeExec.conf

/-- In the trivial execution the robot shows the colour `false` (white) in every
round: its light never changes. -/
theorem oneNodeExec_light (t : ℕ) : lightOf (oneNodeExec.conf t) (0 : Fin 1) = false := rfl

/-- In the trivial execution the robot is stopped in every round. -/
theorem oneNodeExec_stopped (t : ℕ) :
    stoppedIn stoppedState (oneNodeExec.conf t) (0 : Fin 1) := rfl

/-! ## The goals are satisfiable on a trivial instance -/

/-- **The terminating goal is satisfiable**: on the one-node graph a single stopped
robot visits the only node and stops for good. -/
theorem terminatingGoal_trivial : TerminatingGoal oneNodeRun stoppedState := by
  constructor
  · intro v
    have hvlt : v.val < 1 := v.isLt
    refine ⟨0, (0 : Fin 1), ?_⟩
    refine Fin.ext_iff.mpr ?_
    exact (by omega)
  · refine ⟨0, ?_⟩
    intro t ht r
    exact fun hn => hn rfl

/-- **The perpetual goal is satisfiable**: on the one-node graph the robot stands on
the only node in every round, so the node is visited infinitely often. -/
theorem perpetualGoal_trivial : PerpetualGoal oneNodeRun := by
  intro v t
  have hvlt : v.val < 1 := v.isLt
  refine ⟨t, le_rfl, (0 : Fin 1), ?_⟩
  refine Fin.ext_iff.mpr ?_
  exact (by omega)

/-- **Both goals are satisfiable**: the trivial execution meets the terminating goal
and the perpetual goal at once. -/
theorem bothGoal_trivial : BothGoal oneNodeRun stoppedState :=
  ⟨terminatingGoal_trivial, perpetualGoal_trivial⟩

/-! ## The goals are not vacuous -/

/-- A **toy system** with two nodes: one robot, a light of two colours, and an
action that says whether the robot goes to the other node. -/
def twoNodeSystem : System (Fin 1) where
  Pos := Fin 2
  Light := Bool
  Snap := Fin 2 × Bool
  Act := Bool
  Adv := Unit
  look := fun _ c i => ((c i).1, (c i).2)
  move := fun _ c i a => if a then ⟨((c i).1.val + 1) % 2, Nat.mod_lt _ (by omega)⟩
    else (c i).1

/-- The first node of the two-node toy graph. -/
def node0 : twoNodeSystem.Pos := ⟨0, by norm_num⟩

/-- The second node of the two-node toy graph. -/
def node1 : twoNodeSystem.Pos := ⟨1, by norm_num⟩

/-- The **alternating run**: the robot walks from one node to the other for ever and
never stops.  It is a run of the two-node system, not an execution: the point of
it is the pattern of the positions, not a program. -/
def altRun : Run twoNodeSystem Bool :=
  fun t _ => ((⟨t % 2, Nat.mod_lt _ (by omega)⟩, false), true)

/-- The **still run**: the robot stands on the first node for ever, stopped.  The
second node is never visited. -/
def stillRun : Run twoNodeSystem Bool :=
  fun _ _ => ((node0, false), false)

/-- A run in which the robot visits the second node and then stops there: the
first node is visited in the first round only. -/
def visitRun : Run twoNodeSystem Bool :=
  fun t _ => ((if t = 0 then node0 else node1, false), if t = 0 then true else false)

/-- The remainder of a natural number modulo two, as the parity the alternating
run follows. -/
lemma succ_mod_two (t : ℕ) : (t + 1) % 2 = 1 - t % 2 := by
  have h2 : (t + 1) % 2 = (t % 2 + 1) % 2 := by
    rw [Nat.add_mod]
  rw [h2]
  rcases Nat.mod_two_eq_zero_or_one t with h | h <;> simp [h]

/-- In every round of the alternating run the robot is on one of the two nodes, and
in the next round it is on the other one. -/
theorem altRun_positions (t : ℕ) :
    nodeOf (altRun t) (0 : Fin 1) = ⟨t % 2, Nat.mod_lt _ (by omega)⟩ := rfl

/-- **The terminating goal is not vacuous**: a robot that never stops does not meet
it, even though it walks over the whole graph for ever. -/
theorem terminatingGoal_not_trivial : ¬ TerminatingGoal altRun stoppedState := by
  intro h
  obtain ⟨T, hT⟩ := h.2
  have hstop : stoppedIn stoppedState (altRun T) (0 : Fin 1) := by
    by_contra hn
    exact hT T le_rfl (0 : Fin 1) hn
  simp [stoppedIn, stoppedState, altRun] at hstop

/-- **The perpetual goal is not vacuous**: a robot that stands still on one node
never visits the other one. -/
theorem perpetualGoal_not_trivial : ¬ PerpetualGoal stillRun := by
  intro h
  obtain ⟨t', ht', r, hr⟩ := h node1 0
  have hval := congrArg Fin.val hr
  simp [nodeOf, stillRun, node0, node1] at hval

/-- **Both goals are not vacuous**: the still run meets neither of them. -/
theorem bothGoal_not_trivial : ¬ BothGoal stillRun stoppedState := by
  intro h
  exact perpetualGoal_not_trivial h.2

/-- The alternating run meets the perpetual goal: the robot walks over the two
nodes for ever. -/
theorem altRun_perpetual : PerpetualGoal altRun := by
  intro v t
  have hvlt : v.val < 2 := v.isLt
  have hkey : ∃ t' ≥ t, t' % 2 = v.val := by
    by_cases h : t % 2 = v.val
    · exact ⟨t, le_rfl, h⟩
    · refine ⟨t + 1, by omega, ?_⟩
      have h1 : (t + 1) % 2 = 1 - t % 2 := succ_mod_two t
      have htlt : t % 2 < 2 := Nat.mod_lt t (by omega)
      omega
  obtain ⟨t', ht', hmod⟩ := hkey
  refine ⟨t', ht', (0 : Fin 1), ?_⟩
  refine Fin.ext_iff.mpr ?_
  exact hmod

/-- The visit run meets the terminating goal: the robot visits the two nodes and
then stops. -/
theorem visitRun_terminating : TerminatingGoal visitRun stoppedState := by
  constructor
  · intro v
    have hvlt : v.val < 2 := v.isLt
    have hval : v.val = 0 ∨ v.val = 1 := by omega
    rcases hval with h | h
    · exact ⟨0, (0 : Fin 1), Fin.ext_iff.mpr h.symm⟩
    · exact ⟨1, (0 : Fin 1), Fin.ext_iff.mpr h.symm⟩
  · refine ⟨1, ?_⟩
    intro t ht r
    have ht0 : t ≠ 0 := by omega
    have hstate : stoppedIn stoppedState (visitRun t) r := by
      show (if t = 0 then true else false) = false
      simp [ht0]
    exact fun hn => hn hstate

/-- The visit run does not meet the perpetual goal: the first node is visited in
the first round only. -/
theorem not_perpetual_visitRun : ¬ PerpetualGoal visitRun := by
  intro h
  obtain ⟨t', ht', r, hr⟩ := h node0 1
  have ht0 : t' ≠ 0 := by omega
  have hval := congrArg Fin.val hr
  simp [nodeOf, visitRun, node0, node1, ht0] at hval

/-- **The terminating goal does not imply the perpetual goal**: the visit run
visits the two nodes and then stops, so the first node is never visited again. -/
theorem terminating_not_perpetual :
    ¬ (∀ (c : Run twoNodeSystem Bool) (Stop : Bool → Prop),
        TerminatingGoal c Stop → PerpetualGoal c) := by
  intro h
  exact not_perpetual_visitRun (h visitRun stoppedState visitRun_terminating)

/-- **The perpetual goal does not imply the terminating goal**: the alternating run
visits the two nodes for ever, but its robot never stops. -/
theorem perpetual_not_terminating :
    ¬ (∀ (c : Run twoNodeSystem Bool) (Stop : Bool → Prop),
        PerpetualGoal c → TerminatingGoal c Stop) := by
  intro h
  exact terminatingGoal_not_trivial (h altRun stoppedState altRun_perpetual)

/-- **The two goals of the family do not imply each other**: a run that visits
every node and then stops is not a perpetual run, and a run that visits every node
for ever is not a terminating one.  This is why the survey puts the two goals side
by side on the goal axis, with the value `both` above them ([Ooshita2022Ring],
§2.3; [Ilcinkas2019Exploration]). -/
theorem terminating_ne_perpetual :
    (¬ (∀ (c : Run twoNodeSystem Bool) (Stop : Bool → Prop),
        TerminatingGoal c Stop → PerpetualGoal c)) ∧
    (¬ (∀ (c : Run twoNodeSystem Bool) (Stop : Bool → Prop),
        PerpetualGoal c → TerminatingGoal c Stop)) :=
  ⟨terminating_not_perpetual, perpetual_not_terminating⟩

end MobilityMatters.Survey.ExplorationLuminous
