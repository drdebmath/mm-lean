module

public import MobilityMatters.Formalization.ObligationsRing
public import MobilityMatters.Theorems.GridThreeRobotsTwoColours
public import MobilityMatters.Theorems.GridThreeRobotsTwoColoursRange
public import MobilityMatters.Theorems.GridTwoRobots
public import MobilityMatters.Theorems.TorusTwoColours
public import MobilityMatters.Theorems.TorusFourObliviousPhi2
public import MobilityMatters.Theorems.RingStarts
public import MobilityMatters.Theorems.CrashTerminatingColours
public import MobilityMatters.Survey.ExplorationLuminous.PaperRing
public import MobilityMatters.Survey.ExplorationLuminous.Models.GridAsyncStop
public import MobilityMatters.Survey.ExplorationLuminous.Models.RingAsyncStop
public import MobilityMatters.Survey.ExplorationLuminous.Models.RingObliviousAsyncStop
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.GridFsyncStop
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.GridFsyncStopChirality
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.GridFsyncStopPhi2
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.TorusFsyncPerpetualChiralityPhi2
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.TorusFsyncPerpetualPhi2
public import MobilityMatters.Survey.ExplorationLuminous.Models.RingFsyncPerpetualCrash
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.RingAsyncStop
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.GridAsyncStop
public import MobilityMatters.Survey.ExplorationLuminous.Proofs.Fsync
public import MobilityMatters.Survey.ExplorationLuminous.Proofs.RingObliviousAsyncStop
public import MobilityMatters.Survey.ExplorationLuminous.Proofs.RingFsyncPerpetualCrash
public import MobilityMatters.Survey.ExplorationLuminous.Proofs.GridLibrary
public import MobilityMatters.Survey.ExplorationLuminous.Proofs.TorusLibrary
public import MobilityMatters.Survey.ExplorationLuminous.Proofs.Library
public import MobilityMatters.Survey.ExplorationLuminous.Rows.GridAsyncPerpetualChiralityPhi2A1

@[expose] public section


/-!
# The obligations of the family `exploration-luminous` over the repaired models

`MobilityMatters.Formalization.Claims` states, for the twenty-nine variants of the survey's
problem *Exploration by luminous robots*, the results, the lower bounds, the optimality claims
and the open questions as propositions over **a model of the variant**.  This file discharges
the obligations that the models of `MobilityMatters/Survey/ExplorationLuminous/Models.lean` can
host, and it says exactly which ones they cannot.

## What the repair of the model changed

The assembler `MobilityMatters/Assemble/GraphRobots.lean` was repaired, and the obligations of
this file are discharged over the **new** models `model_<variant>` of
`MobilityMatters/Survey/ExplorationLuminous/Models.lean`.  The repair has four points, and
each of them is a theorem of this file (§1).

1. **The `async` value of the scheduler axis is the asynchronous semantics of the shared
   bridge** (`MobilityMatters/Common/Async.lean`): an asynchronous execution is a sequence of
   atomic events with the fairness, and the *frozen* execution -- the one in which nobody is
   ever activated -- is **not** among the executions of the model
   (`Scheduler.frozen_not_admitted`, `graphAsync_frozen_not_admitted`).  The round-based
   executions are special cases of the asynchronous ones (`AsyncRun.of_fair`), so the
   fully synchronous execution of a program is an admissible execution of every asynchronous
   variant: this is the bridge that the discharges of §4 use.
2. **The team of robots is a measure of the algorithm** (`Model.agents`), and the initial
   configuration is the one the *program* prescribes (`GraphRobotProgram.initPos`); no
   instance of the family fixes the team.
3. **The crash budget is a parameter of the variant** (`GraphRobotAxes.crashes`), and not a
   property of the instance.
4. **The grid and the torus are real restrictions of the model**: the instances of a grid
   variant are the grids, and the instances of a torus variant are the tori.

## The discharges that rested on the frozen execution are withdrawn

The previous version of this file discharged seven obligations *vacuously*, on the frozen
execution: the `..._vacuous` bounds and the `no_solves_every_*` lemmas.  The frozen execution
is not admitted any more, so those discharges are **withdrawn**: the asynchronous variants
admit the executions in which the robots move, and the arguments that made every
asynchronous obligation vacuous are gone.  The rows of
`verify/survey/exploration-luminous.md` that rested on them are updated accordingly.

## What is discharged here

| obligation | status | where |
|---|---|---|
| `obligation_lb_Datta2013Local_ring_oblivious_async_stop_0` (at least `k` agents, for every `k < n`) | **stated only** since 12 Nov 2026 (the proof rested on the stopped-state reading of termination, withdrawn by defect queue item 32) | §4 |
| `obligation_optimal_agents_ring_oblivious_async_stop_0` (the number of agents is impossible) | **stated only** since 12 Nov 2026 (the proof rested on the stopped-state reading of termination, withdrawn by defect queue item 32) | §4 |
| `obligation_optimal_colours_ring_oblivious_async_stop_0` (the number of colours is impossible) | **stated only** since 12 Nov 2026 (the proof rested on the stopped-state reading of termination, withdrawn by defect queue item 32) | §4 |
| `open_ring_async_stop_exploration_luminous_0`, `open_grid_async_stop_exploration_luminous_0` (the generator could not state the question) | **proved** (the obligation is `True`) | `trivial` |
| `obligation_Nagahama2022Grid_grid_fsync_stop_0`, `obligation_Nagahama2022Grid_grid_fsync_stop_1` and `open_grid_fsync_stop_exploration_luminous_0` (the grid: three robots with two colours) | **proved**, in the model of the library (`gridLibraryModel`) | §5.1 |
| `obligation_lb_Bramas2023Chirality_grid_fsync_stop_0` (the grid: at least two agents; the uniform `QuestionOn` since the audit of 24 Oct) | **proved vacuously**, in the model of the library (`gridLibraryModel`) | §5.1 |
| `open_torus_fsync_perpetual_phi2_exploration_luminous_0` (the torus: four oblivious robots with `φ = 2`) | **refuted** (the answer is *yes*), in the model of the library (`torusLibraryModel`) | §5.2 |

The model of the variant is not degenerate (`model_ring_oblivious_async_stop_not_degenerate`:
the two oblivious robots that stand still on the two nodes of the two-node ring meet the
terminating goal, read on the configuration since item 32); the three rows of §4 need
[Datta2013Local]'s argument, not formalised.

The **grid** and **torus** obligations are discharged in the *models of the library*
(`GridThreeRobotsTwoColours.lean`, `TorusFourObliviousPhi2.lean`), not in the generated ones:
the generated models ask for an algorithm that meets the goal in **every** instance of the
family, and the theorems of the library are about the grids and the tori of a range (the
machine checks) or about a travelling pattern.  The deviations are recorded in the
docstrings of the two models and in `verify/survey/exploration-luminous.md`.

The ring rows that `MobilityMatters.Formalization.ObligationsRing` settles are **not**
disturbed: that file discharges them in its own models, which fix the team and in which no
algorithm meets the goal.  §6 records the content of the library that bears on the other
obligations of the family.

## The caveat on the oblivious lemma

The lemma of §4 uses two properties of the model of the family, and they are worth recording,
because they make the model **stronger** than the survey's model of the oblivious variants:

* the *memory* axis `oblivious` forces a program to have a **single state**
  (`GraphRobotAlgorithm.Admissible`), so the state of a robot never changes;
* the family reads the *stopped* predicate of the goal on the **state**
  (`GraphRobotProgram.stopped`), and not on the view.

So an oblivious robot of the model either stops for good in the first round -- and then it
never moves, because `GraphRobotProgram.staysWhenStopped` says so -- or it never stops.  The
survey's oblivious robots may stop depending on what they see, so the model is stronger than
the survey's model of the variants `ring-oblivious-fsync-stop` and `ring-oblivious-async-stop`.
The impossibility of §4 is therefore an impossibility **in the model of the assembler**; it
confirms the survey's claim for the variant `ring-oblivious-async-stop`, whose claim is an
impossibility, and it *contradicts* the survey's result for the variant
`ring-oblivious-fsync-stop`, whose claim is an existence claim -- a contradiction that comes
from the shape of the model, and is therefore **not** a `NEGATION PROVED` row.
-/


/-! Since 13 Nov 2026 (stage 3 of the split of the graph-robot engine by assumption) the
declarations of this file are in `Survey/ExplorationLuminous/Proofs/*.lean`, one file per variant
(or per library model), moved verbatim in this namespace; a variant's rows no longer import the
other variants' engines.  This file is the umbrella: it imports them all but
`Proofs/Engine.lean`, the facts about the old graph-robot engine itself (its generic models, the
frozen execution of its `async` value, the two-node program's admissibility read off the old
axes), which the root imports directly, so that this umbrella does not need the old engine. -/
