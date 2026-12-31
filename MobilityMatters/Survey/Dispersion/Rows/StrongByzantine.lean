module

public import MobilityMatters.Survey.Dispersion.Models.Assumptions.StrongByzantine
public import MobilityMatters.Survey.Dispersion.StrongByzTokenSolver
public import MobilityMatters.Survey.Dispersion.PathInstance

@[expose] public section

/-!
# Strong-Byzantine dispersion: the [Molla2021ByzantineGraphs] row over `model_strong_byzantine` (hub task 423)

The variant `strong_byzantine` of the family `dispersion` (audit: hub task 215, accepted at
`b8973472`).  The row is proved **exactly as generated**, over the generated model
`model_strong_byzantine` (`composeTCounted axes_strong_byzantine familyGoal false
parts_strong_byzantine`), with its instance class bound to the rooted starts:

| source | Lean name | status |
|---|---|---|
| [Molla2021ByzantineGraphs] Thm 6 p. 18: dispersion in `O(n^3)` synchronous rounds with at most `⌊n/4 − 1⌋` strong Byzantine robots, gathered start | `obligation_Molla2021ByzantineGraphs_strong_byzantine_0` (instances `Graphs.Rooted w.start`) | PROVED (via `StrongByzTokenSolver.sb_rooted_solver`, hub subtask 511 and its subtasks 525, 526, all sorry-free) |

**How it is proved.**  `StrongByzTokenSolver.sb_rooted_solver` gives one uniform program of
`axes_strong_byzantine` that disperses the good agents on every admitted instance with a rooted
start, `k = n` and `n ≥ 8`, within `1024 n³ + 1024` rounds (a uniform bound).  The row's size
condition `1 ≤ n / 4 − 1` gives `n ≥ 8`; the memory is `Bound.finite`, so nothing is added for the
identifier charge.  The class is inhabited by the path of 8 nodes with its 8 agents on node 0
(`PathInstance.pathInst 6 8`, `witness_ok`).  The program of the subtask (design posted on hub
task 423) is not [Molla2021ByzantineGraphs]'s algorithm in detail but follows its idea: an
explorer group builds the map with a token group as an unforgeable movable marker (two agreeing
lights, which one Byzantine agent cannot forge), then the agents settle by the map.  It is
compiled from an engine-free token explorer (`StrongByzTokenExplorer.exists_correct`, subtask 525)
by `StrongByzTokenCompile.sb_of_explorer` (subtask 526).

**Declared deviations of the audit (#215, ruling of 19 Nov 2026) the proof relies on.**
* *Rooted starts* (`INSTANCE_CLASS`): [Molla2021ByzantineGraphs] Thm 6 p. 18, "when all robots
  start in a gathered configuration"; the model's start is arbitrary, the row is restricted to
  `Graphs.Rooted w.start`.
* *GA-budget*: `f = 1` (`crashes := 1`), so `f ≤ ⌊n/4 − 1⌋` is the size condition `n ≥ 8`.
* *K / GA-known-n*: the program is not given `n`; on the rooted `k = n` starts it reads `n` as the
  round-0 count of co-located agents (argued in the audit, realised by the program of subtask 511).
* *GA-byz-move*: the faulty agent may jump; the program trusts only two agreeing lights, which a
  single agent cannot supply wherever it is.
* *S / E3*: an instruction is read from the lights one round later (constant factor).
* *Stabilisation time*: the time is the least round from which the good agents are dispersed
  and frozen, not the source's termination (engine finding).
* *Labels* `.powTeam 2` (L): identifiers below `k + k²`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.  Import closure: 59 files (budget 60).
-/

namespace MobilityMatters.Survey.Dispersion.RowsStrongByzantine

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Dispersion.Models

open MobilityMatters.Survey.Dispersion.PathInstance in
/-- The witness of the class: the path of 8 nodes with its 8 agents on node 0 (`PathInstance.pathInst`) is
admitted by `axes_strong_byzantine` (connected, `k = n = 8`, labels `0, …, 7`, all good). -/
theorem witness_ok :
    (partsOf axes_strong_byzantine familyGoal).instanceOk axes_strong_byzantine
      (pathInst 6 8 (by norm_num)) := by
  have htree := pathGraph_isTree 7
  dsimp only [Parts.instanceOk, partsOf]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, graphSizeOf_ok_all axes_strong_byzantine.graphSize _,
    rfl, LabelSpaceOk.of_zero _ _ rfl⟩
  · exact ⟨show 1 ≤ 8 by norm_num, le_rfl⟩
  · intro a b hab
    exact Fin.val_injective hab
  · intro i; exact i.isLt
  · exact ⟨show 1 ≤ 8 by norm_num, le_rfl, fun _ => rfl⟩
  · trivial
  · exact htree.1
  · intro _; exact htree.1
  · intro _ u v huv; exact huv.symm
  · exact show 1 ≤ 8 by norm_num

open MobilityMatters.Survey.Dispersion.PathInstance in
/-- **Row `strong_byzantine_0`** ([Molla2021ByzantineGraphs] Thm 6 p. 18, at `f = 1`), exactly as generated,
over `model_strong_byzantine`, with the instance class `INSTANCE_CLASS` binds: the rooted starts.
The class `Covers ∧ k = n ∧ 1 ≤ n/4 − 1 ∧ Rooted` is inhabited by `pathInst 6 8`; on it the solver
of subtask 511 disperses within `1024 n³ + 1024` rounds. -/
theorem obligation_Molla2021ByzantineGraphs_strong_byzantine_0 :
    Claims.dispersion.obligation_Molla2021ByzantineGraphs_strong_byzantine_0 model_strong_byzantine
      model_strong_byzantine_assumptions (fun w => MobilityMatters.Graphs.Rooted w.start) := by
  obtain ⟨alg, halg⟩ := StrongByzTokenSolver.sb_rooted_solver
  unfold Claims.dispersion.obligation_Molla2021ByzantineGraphs_strong_byzantine_0
  have hadm : ∀ w, Covers model_strong_byzantine .finite 0 alg w →
      (partsOf axes_strong_byzantine familyGoal).instanceOk axes_strong_byzantine w :=
    fun w hw => (composeU_admits _ _ _ _ _ _).1 ((Covers_finite _ _ _ _).1 hw)
  have h8 : ∀ w : GraphAgentInstance, 1 ≤ w.n / 4 - 1 → 8 ≤ w.n := fun w h => by omega
  refine ⟨alg, 0, ⟨⟨pathInst 6 8 (by norm_num), ?_, rfl, by decide, fun _ _ => rfl⟩, trivial,
    trivial, ⟨⟨1024, fun w hw => ?_⟩, fun w hw => (halg w (hadm w hw.1) hw.2.2.2 hw.2.1
      (h8 w hw.2.2.1)).2.2⟩,
    fun w hw => (halg w (hadm w hw.1) hw.2.2.2 hw.2.1 (h8 w hw.2.2.1)).1⟩⟩
  · exact (Covers_finite _ _ _ _).2 ((composeU_admits _ _ _ _ _ _).2 witness_ok)
  · exact (halg w (hadm w hw.1) hw.2.2.2 hw.2.1 (h8 w hw.2.2.1)).2.1

end MobilityMatters.Survey.Dispersion.RowsStrongByzantine
