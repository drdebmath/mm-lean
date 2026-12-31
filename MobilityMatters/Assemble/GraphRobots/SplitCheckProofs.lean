module

public import MobilityMatters.Assemble.GraphRobots.SplitCheck
public import MobilityMatters.Survey.ObliviousExploration.Bridge
public import MobilityMatters.Survey.ExplorationLuminous.TriangularOneRobot
public import MobilityMatters.Survey.ObliviousExploration.GridTwoByTwo
public import MobilityMatters.Assemble.GraphRobots.SplitCheckVariants
public import MobilityMatters.Survey.ExplorationLuminous.GridRauch
public import MobilityMatters.Survey.ExplorationLuminous.GridNagahamaThree
public import MobilityMatters.Survey.ExplorationLuminous.GridTwoOneColourRun

@[expose] public section

/-!
# The split of the graph-robot engine by assumption: the models the proofs build

Stage 2 of the split (13 Nov 2026, `ownscratch/assumption-split-2/`) restated the proofs of the
converted variants over the meanings of their assumptions.  One proof file builds models of its
own from the parts: `Survey/ObliviousExploration/Bridge.lean` (the variants `ring` and
`ring-ssync` with the papers' weak multiplicity detection, restricted to a family of rings).  This
file proves that they are the models the old engine assembled from the same axes, so the rows
stated over them say what they said before.  Nothing imports this file but the root.
-/

namespace MobilityMatters.Assemble.GraphRobots.SplitCheck

open MobilityMatters.Survey.ObliviousExploration

/-- The parts of `ring` with the weak detection are the ones the old engine reads off `axesRingW`. -/
theorem partsRingW_eq :
    Bridge.partsRingW =
      wholeViewParts Bridge.axesRingW Models.goal_ring.family Models.goal_ring.goal := by
  unfold Bridge.partsRingW Models.parts_ring
  (simp only [memory_oblivious, memory_fsta, memory_fcom, memory_lights,
      chirality_none, chirality_common, exclusivity_towers, exclusivity_exclusive,
      faults_none, faults_crash, faults_weakByzantine, faults_strongByzantine,
      frameConsistency_perRound, frameConsistency_perRobot]) <;> rfl

/-- The parts of `ring-ssync` with the weak detection are the old engine's. -/
theorem partsRingSsyncW_eq :
    Bridge.partsRingSsyncW =
      wholeViewParts Bridge.axesRingSsyncW Models.goal_ring_ssync.family
        Models.goal_ring_ssync.goal := by
  unfold Bridge.partsRingSsyncW Models.parts_ring_ssync
  (simp only [memory_oblivious, memory_fsta, memory_fcom, memory_lights,
      chirality_none, chirality_common, exclusivity_towers, exclusivity_exclusive,
      faults_none, faults_crash, faults_weakByzantine, faults_strongByzantine,
      frameConsistency_perRound, frameConsistency_perRobot]) <;> rfl

/-- `Bridge.modelRingW` is the old engine's model of `axesRingW`, restricted. -/
theorem modelRingW_eq (Q : ℕ → Prop) :
    Bridge.modelRingW Q = restrictModel (assemble Bridge.axesRingW Models.goal_ring) Q
      (fun _ _ => True) := by
  unfold Bridge.modelRingW
  rw [partsRingW_eq, assemble_eq_ringWholeView Bridge.axesRingW Models.goal_ring rfl rfl]

/-- `Bridge.modelRingSsyncW` is the old engine's model of `axesRingSsyncW`, restricted. -/
theorem modelRingSsyncW_eq (Q : ℕ → Prop) :
    Bridge.modelRingSsyncW Q =
      restrictModel (assemble Bridge.axesRingSsyncW Models.goal_ring_ssync) Q (fun _ _ => True) := by
  unfold Bridge.modelRingSsyncW
  rw [partsRingSsyncW_eq, assemble_eq_ringWholeView Bridge.axesRingSsyncW Models.goal_ring_ssync rfl
    rfl]

/-! ## Stage 3 (13 Nov 2026): the two helper lemmas have their old generality again

Stage 2 restated `TriangularOneRobot.not_task_one` and `Bridge.explorable_of_task` over the parts
with the hypotheses `P.exclusivity = Towers.meaning` and `P.faults = None.meaning`, which lost the
exclusive case of the first and every faulty value of the second.  Stage 3 takes instead the
properties every value has (`Exclusivity.Meaning.AdmitsSolo`, `Faults.Meaning.AdmitsFaultFree`).
The two theorems below are the **old statements**, verbatim (over the old engine, any `axes`),
derived from the new ones: the loss is gone. -/

open MobilityMatters.Survey.ExplorationLuminous in
/-- The old `TriangularOneRobot.not_task_one` (before 13 Nov 2026, stage 2), for **every**
exclusivity and every faults-free axes, derived from the restated lemma. -/
theorem old_not_task_one (axes : GraphRobotAxes) (hst : axes.start = .designated)
    (hf : axes.faults = .none) (hs : axes.scheduler = .fsync)
    (hφ1 : 1 ≤ axes.visibility.range) (hφ : axes.visibility.range ≤ 2)
    (alg : TriRobotAlgorithm) (hk : alg.team ≤ 1) :
    ¬ triTask axes .explorationLuminous .perpetual alg TriangularOneRobot.grid11 := by
  have hsolo : (exclusivityOf axes.exclusivity).AdmitsSolo :=
    fun _ _ t i j hij => absurd (Subsingleton.elim i j) hij
  exact TriangularOneRobot.not_task_one (triParts axes .explorationLuminous .perpetual)
    (by show startOf axes.start = _; rw [hst]; rfl)
    (by show faultsOf axes.faults = _; rw [hf, faults_none])
    (by show schedulerOf axes.scheduler = _; rw [hs]; rfl)
    hsolo goal_el_perpetual.symm hφ1 hφ alg hk

open MobilityMatters.Survey.ObliviousExploration in
/-- The old `Bridge.explorable_of_task` (before 13 Nov 2026, stage 2), for **every** faults
value, derived from the restated lemma. -/
theorem old_explorable_of_task (axes : GraphRobotAxes) (hmult : axes.multiplicity = .weak)
    (hs : axes.scheduler ≠ .sequential) (hstart : axes.start = .towerFree)
    (hch : axes.chirality ≠ .common) (hex : axes.exclusivity ≠ .exclusive)
    (p : ObliviousRingProgram) (w : ObliviousRingInstance) (hk : 0 < p.robots)
    (h : obliviousRingTask axes .terminating p w) :
    MobilityMatters.Papers.Flocchini2013Ring.Explorable w.n p.robots := by
  have hex' : exclusivityOf axes.exclusivity = Assumptions.Engine.Exclusivity.Towers.meaning := by
    cases hx' : axes.exclusivity with
    | towers => exact exclusivity_towers.symm
    | exclusive => exact absurd hx' hex
  have hff : (faultsOf axes.faults).AdmitsFaultFree := fun f _ _ _ _ e =>
    ⟨fun _ => (e.faultsOk f).1, fun _ => (e.faultsOk f).2.1, fun _ => (e.faultsOk f).2.2,
      fun _ => (e.faultsOk f).2.2⟩
  exact Bridge.explorable_of_task (wholeViewParts axes .obliviousExploration .terminating)
    (by show multiplicityOf axes.multiplicity = _; rw [hmult]; rfl)
    (schedulerOf_admitsFSync _ hs)
    (by show startOf axes.start = _; rw [hstart]; rfl)
    hch hex' hff goal_oe_terminating.symm p w hk h

/-! ## Stage 3 (13 Nov 2026): the restated lemmas of the grid of `oblivious-exploration`

The variant `grid` is composed from its own assumption files (`Topology/GridWholeView.lean`);
three public lemmas of its proofs were stated over the old full-view engine and are restated over
the composed model.  Their old statements follow. -/

open MobilityMatters.Survey.ObliviousExploration in
/-- The old `GridTwoByTwo.program_fails`, over `ObliviousGridFull.fullTask` and the variant's axes. -/
theorem old_program_fails (P : GridRobotProgram 1 1) (hr : P.robots = 3) :
    ¬ Assemble.ObliviousGridFull.fullTask Models.axes_grid .obliviousExploration .terminating
      ⟨1, 1, P⟩ GridTwoByTwo.twoWorld := by
  have h := GridTwoByTwo.program_fails P hr
  rw [oblivious_exploration.parts_grid_eq] at h
  exact h

open MobilityMatters.Survey.ObliviousExploration in
/-- The old `GridTwoByTwo.sound`, over `ObliviousGridFull.fullTask` and the variant's axes. -/
theorem old_sound (P : GridRobotProgram 1 1) (hr : P.robots = 3) (b : Fin 7 → Option (Fin 3))
    (L : GridTwoByTwo.Lasso) (hc : GridTwoByTwo.check b L = true)
    (hcons : ∀ k v, b k = some v → GridTwoByTwo.betaC P.compute k = v) :
    ¬ Assemble.ObliviousGridFull.fullTask Models.axes_grid .obliviousExploration .terminating
      ⟨1, 1, P⟩ GridTwoByTwo.twoWorld := by
  have h := GridTwoByTwo.sound P hr b L hc hcons
  rw [oblivious_exploration.parts_grid_eq] at h
  exact h

open MobilityMatters.Survey.ObliviousExploration in
/-- The old `GeneratedGrid.holdsRun_async_of_fair`, over the old engine's `Scheduler.holdsRun`
(the new statement is its unfolding). -/
theorem old_holdsRun_async_of_fair {ι : Type*} {sys : Common.System ι} {S : Type*}
    {alg : Common.Algorithm sys S}
    [Fintype ι] (e : Common.Execution sys alg) (h : e.sched.Fair) :
    Scheduler.holdsRun .async e.toRelaxed :=
  GeneratedGrid.holdsRun_async_of_fair e h

/-! ## Stage 3 (13 Nov 2026): the restated lemmas of the egocentric grid

The ten grid variants of `exploration-luminous` on the egocentric grid are composed from their own
assumption files (`Topology/GridEgo.lean`); the public lemmas of their proofs that were stated over
the old `Assemble.GridEgo` (its `egoTask`, `egoEnv`, `EgoAlgorithm.Admissible`,
`EgoProgram.startConfig` at a start policy) are restated over the composed model.  Their old
statements follow, for every axes where the old lemma was generic. -/

open Assemble.GridEgo Survey.ExplorationLuminous in
/-- The old `GridOneRobot.not_explores_one`, for every axes (any exclusivity, chirality, memory). -/
theorem old_grid_not_explores_one (axes : GraphRobotAxes) (hst : axes.start = .designated)
    (hf : axes.faults = .none) (hs : axes.scheduler = .fsync)
    (hφ1 : 1 ≤ axes.visibility.range) (hφ : axes.visibility.range ≤ 2)
    (alg : EgoAlgorithm) (hk : alg.team ≤ 1) :
    ∃ e : EgoProgram.Run alg.program GridOneRobot.grid9.a GridOneRobot.grid9.b
        axes.visibility.range,
      e.conf 0 = alg.program.startConfig axes.start GridOneRobot.grid9 axes.visibility.range ∧
      egoEnv axes e ∧ Scheduler.holdsRun axes.scheduler e ∧ Common.NoFaults e ∧
      ∃ D : Fin 9 × Fin 9, ∀ t r, (e.conf t r).1.1 ≠ D := by
  obtain ⟨e, h0, henv, hrun, hnf, D, hD⟩ :=
    GridOneRobot.not_explores_one (gridEgoParts axes .explorationLuminous .terminating)
      (by show startOf axes.start = _; rw [hst]; rfl)
      (by show faultsOf axes.faults = _; rw [hf, faults_none])
      (by show schedulerOf axes.scheduler = _; rw [hs]; rfl)
      (fun _ _ t i j hij => absurd (Subsingleton.elim i j) hij) hφ1 hφ alg hk
  exact ⟨e, h0.trans (gridEgo_startConfig_eq _ _ _ _), henv, hrun, hnf, D, hD⟩

open Assemble.GridEgo Survey.ExplorationLuminous in
/-- The old `GridOneRobot.not_task_one`, for every axes. -/
theorem old_grid_not_task_one (axes : GraphRobotAxes) (hst : axes.start = .designated)
    (hf : axes.faults = .none) (hs : axes.scheduler = .fsync)
    (hφ1 : 1 ≤ axes.visibility.range) (hφ : axes.visibility.range ≤ 2)
    (alg : EgoAlgorithm) (hk : alg.team ≤ 1) :
    ¬ egoTask axes .explorationLuminous .terminating alg GridOneRobot.grid9 := by
  rw [gridEgo_task_eq]
  exact GridOneRobot.not_task_one (gridEgoParts axes .explorationLuminous .terminating)
    (by show startOf axes.start = _; rw [hst]; rfl)
    (by show faultsOf axes.faults = _; rw [hf, faults_none])
    (by show schedulerOf axes.scheduler = _; rw [hs]; rfl)
    (fun _ _ t i j hij => absurd (Subsingleton.elim i j) hij) goal_el_terminating.symm hφ1 hφ alg hk

open Assemble.GridEgo Survey.ExplorationLuminous in
/-- The old `GridTwoOneColour.not_task_two`. -/
theorem old_not_task_two (alg : EgoAlgorithm) (hk : alg.team = 2) (hc : alg.colours = 1)
    (hs : alg.states = 1) :
    ¬ egoTask Models.axes_grid_fsync_stop_chirality_phi2 .explorationLuminous .terminating alg
      GridTwoOneColour.grid20 := by
  have h := GridTwoOneColour.not_task_two alg hk hc hs
  rw [exploration_luminous.parts_grid_fsync_stop_chirality_phi2_eq] at h
  rw [gridEgo_task_eq]
  exact h

open Assemble.GridEgo Survey.ExplorationLuminous in
/-- The old `GridNagahama.n_solves`. -/
theorem old_n_solves (w : GridRobotInstance) :
    egoTask Models.axes_grid_fsync_stop_chirality_phi2 .explorationLuminous .terminating
      GridNagahama.nAlg w := by
  have h := GridNagahama.n_solves w
  rw [exploration_luminous.parts_grid_fsync_stop_chirality_phi2_eq] at h
  rw [gridEgo_task_eq]
  exact h

open Assemble.GridEgo Survey.ExplorationLuminous in
/-- The old `GridNagahama.Three.t_solves`. -/
theorem old_t_solves (w : GridRobotInstance) :
    egoTask Models.axes_grid_fsync_stop_chirality_phi2 .explorationLuminous .terminating
      GridNagahama.Three.tAlg w := by
  have h := GridNagahama.Three.t_solves w
  rw [exploration_luminous.parts_grid_fsync_stop_chirality_phi2_eq] at h
  rw [gridEgo_task_eq]
  exact h

open Assemble.GridEgo Survey.ExplorationLuminous in
/-- The old `GridRauch.rauch_solves` (since hub task #154 P1, `parts_grid_fsync_perpetual` asks the
exclusive perpetual goal, whose first conjunct is the old perpetual goal). -/
theorem old_rauch_solves (w : GridRobotInstance) (hw : 3 ≤ w.a ∧ 3 ≤ w.b) :
    egoTask Models.axes_grid_fsync_perpetual .explorationLuminous .perpetual GridRauch.alg w := by
  have h := GridRauch.rauch_solves w hw.1 hw.2
  rw [exploration_luminous.parts_grid_fsync_perpetual_eq] at h
  rw [gridEgo_task_eq]
  intro e h0 henv hrun
  exact (h e h0 henv hrun).1

open Assemble.GridEgo Survey.ExplorationLuminous in
/-- The old `GridNagahama.nAlg_admissible`. -/
theorem old_nAlg_admissible :
    GridNagahama.nAlg.Admissible Models.axes_grid_fsync_stop_chirality_phi2 true := by
  have h := GridNagahama.nAlg_admissible
  rw [exploration_luminous.parts_grid_fsync_stop_chirality_phi2_eq] at h
  exact (gridEgo_admissible_iff _ _ _ _ _).mpr h

open Assemble.GridEgo Survey.ExplorationLuminous in
/-- The old `GridNagahama.Three.tAlg_admissible`. -/
theorem old_tAlg_admissible :
    GridNagahama.Three.tAlg.Admissible Models.axes_grid_fsync_stop_chirality_phi2 true := by
  have h := GridNagahama.Three.tAlg_admissible
  rw [exploration_luminous.parts_grid_fsync_stop_chirality_phi2_eq] at h
  exact (gridEgo_admissible_iff _ _ _ _ _).mpr h

open Assemble.GridEgo Survey.ExplorationLuminous in
/-- The old `GridRauch.alg_admissible`. -/
theorem old_rauch_alg_admissible :
    GridRauch.alg.Admissible Models.axes_grid_fsync_perpetual true := by
  have h := GridRauch.alg_admissible
  rw [exploration_luminous.parts_grid_fsync_perpetual_eq] at h
  -- Since hub task 375 the parts carry Rauch's instance condition (`fits`), which
  -- `Admissible` does not read: the arguments are given so that `h` is used up to it.
  exact (gridEgo_admissible_iff Models.axes_grid_fsync_perpetual
    Models.goal_grid_fsync_perpetual.family Models.goal_grid_fsync_perpetual.goal true
    GridRauch.alg).mpr h

open Assemble.GridEgo Survey.ExplorationLuminous in
/-- The old `GridNagahama.start_corr` (the start configurations are definitionally equal). -/
theorem old_start_corr (w : GridRobotInstance) :
    GridNagahama.CorrN (GridNagahama.nProgram.startConfig .designated w 2)
      (GridNagahama.startA w.a w.b) :=
  GridNagahama.start_corr w

open Assemble.GridEgo Survey.ExplorationLuminous in
/-- The old `GridNagahama.Three.start_corr3`. -/
theorem old_start_corr3 (w : GridRobotInstance) :
    GridNagahama.Three.CorrN3 (fun j => (GridNagahama.Three.tProgram.startConfig .designated w 2 j).1)
      (GridNagahama.startA w.a w.b) :=
  GridNagahama.Three.start_corr3 w

open Assemble.GridEgo Survey.ExplorationLuminous in
/-- The old `GridRauch.start_ms`. -/
theorem old_start_ms (w : GridRobotInstance) :
    GridRauch.msOf (fun j => (GridRauch.program.startConfig .designated w 1 j).1) =
      {(GridRauch.natPt (GridRauch.initNat w.a w.b 0), GridRauch.cL),
        (GridRauch.natPt (GridRauch.initNat w.a w.b 1), GridRauch.cL),
        (GridRauch.natPt (GridRauch.initNat w.a w.b 2), GridRauch.cF)} :=
  GridRauch.start_ms w

end MobilityMatters.Assemble.GraphRobots.SplitCheck
