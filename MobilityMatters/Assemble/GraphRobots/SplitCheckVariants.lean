module

public import MobilityMatters.Assemble.GraphRobots.SplitCheck
public import MobilityMatters.Survey.ExplorationLuminous.Models.GridAsyncPerpetualChirality
public import MobilityMatters.Survey.ExplorationLuminous.Models.GridAsyncPerpetualChiralityPhi2
public import MobilityMatters.Survey.ExplorationLuminous.Models.GridAsyncPerpetualPhi2
public import MobilityMatters.Survey.ExplorationLuminous.Models.GridAsyncPerpetualPhi3
public import MobilityMatters.Survey.ExplorationLuminous.Models.GridAsyncStop
public import MobilityMatters.Survey.ExplorationLuminous.Models.GridAsyncStopChirality
public import MobilityMatters.Survey.ExplorationLuminous.Models.GridAsyncStopChiralityPhi2
public import MobilityMatters.Survey.ExplorationLuminous.Models.GridAsyncStopPhi2
public import MobilityMatters.Survey.ExplorationLuminous.Models.GridFsyncPerpetual
public import MobilityMatters.Survey.ExplorationLuminous.Models.GridFsyncStopChiralityPhi2
public import MobilityMatters.Survey.ExplorationLuminous.Models.RingObliviousAsyncStop
public import MobilityMatters.Survey.ExplorationLuminous.Models.TriangularFsyncPerpetual
public import MobilityMatters.Survey.ExplorationLuminous.Models.TriangularFsyncPerpetualChiralityPhi2
public import MobilityMatters.Survey.ObliviousExploration.Models.Grid
public import MobilityMatters.Survey.ObliviousExploration.Models.Ring
public import MobilityMatters.Survey.ObliviousExploration.Models.RingExclusivePerpetual
public import MobilityMatters.Survey.ObliviousExploration.Models.RingSsync

@[expose] public section

/-!
# The split of the graph-robot engine by assumption: the converted variants

GENERATED FILE, by `scripts/generate_models.py`

For every variant whose model is composed from the files of its own assumptions
(`GRAPHROBOT_SPLIT_VARIANTS` of the generator), the composed model **is** the model the
old engine assembles from the variant's axes: `model_<v> = Assemble.GraphRobots.assemble
axes_<v> goal_<v>` (since 13 Nov 2026, stage 2, by rewriting with the value theorems of
`SplitCheck.lean` -- the value files state the plain readings -- and the topology's
`assemble_eq_*`; no longer `rfl`).  Nothing imports this file but the root; the values and the
topologies are checked in `Assemble/GraphRobots/SplitCheck.lean`.
-/

namespace MobilityMatters.Assemble.GraphRobots.SplitCheck

/-- The meanings of the assumptions of the variant `grid_async_perpetual_chirality` of `exploration-luminous` are the ones the old
engine reads off its axes, with the variant's own goal (`GRID_EGO_GOAL`, hub task #154 P1) and instance condition `fits` (GR4, hub task 375). -/
theorem exploration_luminous.parts_grid_async_perpetual_chirality_eq :
    MobilityMatters.Survey.ExplorationLuminous.Models.parts_grid_async_perpetual_chirality =
      { gridEgoParts MobilityMatters.Survey.ExplorationLuminous.Models.axes_grid_async_perpetual_chirality
          MobilityMatters.Survey.ExplorationLuminous.Models.goal_grid_async_perpetual_chirality.family
          MobilityMatters.Survey.ExplorationLuminous.Models.goal_grid_async_perpetual_chirality.goal with
        goal := Assemble.GraphRobots.Assumptions.Family.Goal.ExplorationLuminous.ExclusivePerpetual.meaning
        fits := fun k w => k ≤ w.a ∧ k ≤ w.b
      } := by
  unfold MobilityMatters.Survey.ExplorationLuminous.Models.parts_grid_async_perpetual_chirality
  (simp only [memory_oblivious, memory_fsta, memory_fcom, memory_lights,
      chirality_none, chirality_common, exclusivity_towers, exclusivity_exclusive,
      faults_none, faults_crash, faults_weakByzantine, faults_strongByzantine,
      frameConsistency_perRound, frameConsistency_perRobot]) <;> rfl

/-- The meanings of the assumptions of the variant `grid_async_perpetual_chirality_phi2` of `exploration-luminous` are the ones the old
engine reads off its axes, with the source's instance condition `fits` (engine finding
GR4, hub task 375). -/
theorem exploration_luminous.parts_grid_async_perpetual_chirality_phi2_eq :
    MobilityMatters.Survey.ExplorationLuminous.Models.parts_grid_async_perpetual_chirality_phi2 =
      { gridEgoParts MobilityMatters.Survey.ExplorationLuminous.Models.axes_grid_async_perpetual_chirality_phi2
          MobilityMatters.Survey.ExplorationLuminous.Models.goal_grid_async_perpetual_chirality_phi2.family
          MobilityMatters.Survey.ExplorationLuminous.Models.goal_grid_async_perpetual_chirality_phi2.goal with
        fits := fun k w => k ≤ w.a ∧ k ≤ w.b } := by
  unfold MobilityMatters.Survey.ExplorationLuminous.Models.parts_grid_async_perpetual_chirality_phi2
  (simp only [memory_oblivious, memory_fsta, memory_fcom, memory_lights,
      chirality_none, chirality_common, exclusivity_towers, exclusivity_exclusive,
      faults_none, faults_crash, faults_weakByzantine, faults_strongByzantine,
      frameConsistency_perRound, frameConsistency_perRobot]) <;> rfl

/-- The composed model of the variant `grid_async_perpetual_chirality_phi2` of `exploration-luminous` is the old engine's (`Assemble.GridEgo.assemble`), restricted to
the instances of the source's condition `fits` (GR4, hub task 375). -/
theorem exploration_luminous.model_grid_async_perpetual_chirality_phi2_eq_assemble :
    MobilityMatters.Survey.ExplorationLuminous.Models.model_grid_async_perpetual_chirality_phi2 =
      { Assemble.GridEgo.assemble MobilityMatters.Survey.ExplorationLuminous.Models.axes_grid_async_perpetual_chirality_phi2 MobilityMatters.Survey.ExplorationLuminous.Models.goal_grid_async_perpetual_chirality_phi2 true with
        admits := fun alg w => MobilityMatters.Survey.ExplorationLuminous.Models.parts_grid_async_perpetual_chirality_phi2.fits alg.1.team w ∧
          (Assemble.GridEgo.assemble MobilityMatters.Survey.ExplorationLuminous.Models.axes_grid_async_perpetual_chirality_phi2 MobilityMatters.Survey.ExplorationLuminous.Models.goal_grid_async_perpetual_chirality_phi2 true).admits alg w } := by
  unfold MobilityMatters.Survey.ExplorationLuminous.Models.model_grid_async_perpetual_chirality_phi2
  rw [exploration_luminous.parts_grid_async_perpetual_chirality_phi2_eq]
  exact assemble_withFits_eq_gridEgo MobilityMatters.Survey.ExplorationLuminous.Models.axes_grid_async_perpetual_chirality_phi2
    MobilityMatters.Survey.ExplorationLuminous.Models.goal_grid_async_perpetual_chirality_phi2 true _ rfl rfl

/-- The meanings of the assumptions of the variant `grid_async_perpetual_phi2` of `exploration-luminous` are the ones the old
engine reads off its axes, with the source's instance condition `fits` (engine finding
GR4, hub task 375). -/
theorem exploration_luminous.parts_grid_async_perpetual_phi2_eq :
    MobilityMatters.Survey.ExplorationLuminous.Models.parts_grid_async_perpetual_phi2 =
      { gridEgoParts MobilityMatters.Survey.ExplorationLuminous.Models.axes_grid_async_perpetual_phi2
          MobilityMatters.Survey.ExplorationLuminous.Models.goal_grid_async_perpetual_phi2.family
          MobilityMatters.Survey.ExplorationLuminous.Models.goal_grid_async_perpetual_phi2.goal with
        fits := fun k w => k ≤ w.a ∧ k ≤ w.b } := by
  unfold MobilityMatters.Survey.ExplorationLuminous.Models.parts_grid_async_perpetual_phi2
  (simp only [memory_oblivious, memory_fsta, memory_fcom, memory_lights,
      chirality_none, chirality_common, exclusivity_towers, exclusivity_exclusive,
      faults_none, faults_crash, faults_weakByzantine, faults_strongByzantine,
      frameConsistency_perRound, frameConsistency_perRobot]) <;> rfl

/-- The composed model of the variant `grid_async_perpetual_phi2` of `exploration-luminous` is the old engine's (`Assemble.GridEgo.assemble`), restricted to
the instances of the source's condition `fits` (GR4, hub task 375). -/
theorem exploration_luminous.model_grid_async_perpetual_phi2_eq_assemble :
    MobilityMatters.Survey.ExplorationLuminous.Models.model_grid_async_perpetual_phi2 =
      { Assemble.GridEgo.assemble MobilityMatters.Survey.ExplorationLuminous.Models.axes_grid_async_perpetual_phi2 MobilityMatters.Survey.ExplorationLuminous.Models.goal_grid_async_perpetual_phi2 true with
        admits := fun alg w => MobilityMatters.Survey.ExplorationLuminous.Models.parts_grid_async_perpetual_phi2.fits alg.1.team w ∧
          (Assemble.GridEgo.assemble MobilityMatters.Survey.ExplorationLuminous.Models.axes_grid_async_perpetual_phi2 MobilityMatters.Survey.ExplorationLuminous.Models.goal_grid_async_perpetual_phi2 true).admits alg w } := by
  unfold MobilityMatters.Survey.ExplorationLuminous.Models.model_grid_async_perpetual_phi2
  rw [exploration_luminous.parts_grid_async_perpetual_phi2_eq]
  exact assemble_withFits_eq_gridEgo MobilityMatters.Survey.ExplorationLuminous.Models.axes_grid_async_perpetual_phi2
    MobilityMatters.Survey.ExplorationLuminous.Models.goal_grid_async_perpetual_phi2 true _ rfl rfl

/-- The meanings of the assumptions of the variant `grid_async_perpetual_phi3` of `exploration-luminous` are the ones the old
engine reads off its axes, with the source's instance condition `fits` (engine finding
GR4, hub task 375). -/
theorem exploration_luminous.parts_grid_async_perpetual_phi3_eq :
    MobilityMatters.Survey.ExplorationLuminous.Models.parts_grid_async_perpetual_phi3 =
      { gridEgoParts MobilityMatters.Survey.ExplorationLuminous.Models.axes_grid_async_perpetual_phi3
          MobilityMatters.Survey.ExplorationLuminous.Models.goal_grid_async_perpetual_phi3.family
          MobilityMatters.Survey.ExplorationLuminous.Models.goal_grid_async_perpetual_phi3.goal with
        fits := fun k w => k ≤ w.a ∧ k ≤ w.b } := by
  unfold MobilityMatters.Survey.ExplorationLuminous.Models.parts_grid_async_perpetual_phi3
  (simp only [memory_oblivious, memory_fsta, memory_fcom, memory_lights,
      chirality_none, chirality_common, exclusivity_towers, exclusivity_exclusive,
      faults_none, faults_crash, faults_weakByzantine, faults_strongByzantine,
      frameConsistency_perRound, frameConsistency_perRobot]) <;> rfl

/-- The composed model of the variant `grid_async_perpetual_phi3` of `exploration-luminous` is the old engine's (`Assemble.GridEgo.assemble`), restricted to
the instances of the source's condition `fits` (GR4, hub task 375). -/
theorem exploration_luminous.model_grid_async_perpetual_phi3_eq_assemble :
    MobilityMatters.Survey.ExplorationLuminous.Models.model_grid_async_perpetual_phi3 =
      { Assemble.GridEgo.assemble MobilityMatters.Survey.ExplorationLuminous.Models.axes_grid_async_perpetual_phi3 MobilityMatters.Survey.ExplorationLuminous.Models.goal_grid_async_perpetual_phi3 true with
        admits := fun alg w => MobilityMatters.Survey.ExplorationLuminous.Models.parts_grid_async_perpetual_phi3.fits alg.1.team w ∧
          (Assemble.GridEgo.assemble MobilityMatters.Survey.ExplorationLuminous.Models.axes_grid_async_perpetual_phi3 MobilityMatters.Survey.ExplorationLuminous.Models.goal_grid_async_perpetual_phi3 true).admits alg w } := by
  unfold MobilityMatters.Survey.ExplorationLuminous.Models.model_grid_async_perpetual_phi3
  rw [exploration_luminous.parts_grid_async_perpetual_phi3_eq]
  exact assemble_withFits_eq_gridEgo MobilityMatters.Survey.ExplorationLuminous.Models.axes_grid_async_perpetual_phi3
    MobilityMatters.Survey.ExplorationLuminous.Models.goal_grid_async_perpetual_phi3 true _ rfl rfl

/-- The meanings of the assumptions of the variant `grid_async_stop` of `exploration-luminous` are the ones the old
engine reads off its axes (each value file's plain reading is the old engine's guarded one
at that value: the value theorems above). -/
theorem exploration_luminous.parts_grid_async_stop_eq :
    MobilityMatters.Survey.ExplorationLuminous.Models.parts_grid_async_stop =
      gridEgoParts MobilityMatters.Survey.ExplorationLuminous.Models.axes_grid_async_stop
        MobilityMatters.Survey.ExplorationLuminous.Models.goal_grid_async_stop.family
        MobilityMatters.Survey.ExplorationLuminous.Models.goal_grid_async_stop.goal := by
  unfold MobilityMatters.Survey.ExplorationLuminous.Models.parts_grid_async_stop
  (simp only [memory_oblivious, memory_fsta, memory_fcom, memory_lights,
      chirality_none, chirality_common, exclusivity_towers, exclusivity_exclusive,
      faults_none, faults_crash, faults_weakByzantine, faults_strongByzantine,
      frameConsistency_perRound, frameConsistency_perRobot]) <;> rfl

/-- The composed model of the variant `grid_async_stop` of `exploration-luminous` is the old engine's (`Assemble.GridEgo.assemble`). -/
theorem exploration_luminous.model_grid_async_stop_eq_assemble :
    MobilityMatters.Survey.ExplorationLuminous.Models.model_grid_async_stop =
      Assemble.GridEgo.assemble MobilityMatters.Survey.ExplorationLuminous.Models.axes_grid_async_stop
        MobilityMatters.Survey.ExplorationLuminous.Models.goal_grid_async_stop true := by
  unfold MobilityMatters.Survey.ExplorationLuminous.Models.model_grid_async_stop
  rw [exploration_luminous.parts_grid_async_stop_eq]
  exact (assemble_eq_gridEgo MobilityMatters.Survey.ExplorationLuminous.Models.axes_grid_async_stop
    MobilityMatters.Survey.ExplorationLuminous.Models.goal_grid_async_stop true rfl rfl).symm

/-- The meanings of the assumptions of the variant `grid_async_stop_chirality` of `exploration-luminous` are the ones the old
engine reads off its axes (each value file's plain reading is the old engine's guarded one
at that value: the value theorems above). -/
theorem exploration_luminous.parts_grid_async_stop_chirality_eq :
    MobilityMatters.Survey.ExplorationLuminous.Models.parts_grid_async_stop_chirality =
      gridEgoParts MobilityMatters.Survey.ExplorationLuminous.Models.axes_grid_async_stop_chirality
        MobilityMatters.Survey.ExplorationLuminous.Models.goal_grid_async_stop_chirality.family
        MobilityMatters.Survey.ExplorationLuminous.Models.goal_grid_async_stop_chirality.goal := by
  unfold MobilityMatters.Survey.ExplorationLuminous.Models.parts_grid_async_stop_chirality
  (simp only [memory_oblivious, memory_fsta, memory_fcom, memory_lights,
      chirality_none, chirality_common, exclusivity_towers, exclusivity_exclusive,
      faults_none, faults_crash, faults_weakByzantine, faults_strongByzantine,
      frameConsistency_perRound, frameConsistency_perRobot]) <;> rfl

/-- The composed model of the variant `grid_async_stop_chirality` of `exploration-luminous` is the old engine's (`Assemble.GridEgo.assemble`). -/
theorem exploration_luminous.model_grid_async_stop_chirality_eq_assemble :
    MobilityMatters.Survey.ExplorationLuminous.Models.model_grid_async_stop_chirality =
      Assemble.GridEgo.assemble MobilityMatters.Survey.ExplorationLuminous.Models.axes_grid_async_stop_chirality
        MobilityMatters.Survey.ExplorationLuminous.Models.goal_grid_async_stop_chirality true := by
  unfold MobilityMatters.Survey.ExplorationLuminous.Models.model_grid_async_stop_chirality
  rw [exploration_luminous.parts_grid_async_stop_chirality_eq]
  exact (assemble_eq_gridEgo MobilityMatters.Survey.ExplorationLuminous.Models.axes_grid_async_stop_chirality
    MobilityMatters.Survey.ExplorationLuminous.Models.goal_grid_async_stop_chirality true rfl rfl).symm

/-- The meanings of the assumptions of the variant `grid_async_stop_chirality_phi2` of `exploration-luminous` are the ones the old
engine reads off its axes, with the source's instance condition `fits` (engine finding
GR4, hub task 375). -/
theorem exploration_luminous.parts_grid_async_stop_chirality_phi2_eq :
    MobilityMatters.Survey.ExplorationLuminous.Models.parts_grid_async_stop_chirality_phi2 =
      { gridEgoParts MobilityMatters.Survey.ExplorationLuminous.Models.axes_grid_async_stop_chirality_phi2
          MobilityMatters.Survey.ExplorationLuminous.Models.goal_grid_async_stop_chirality_phi2.family
          MobilityMatters.Survey.ExplorationLuminous.Models.goal_grid_async_stop_chirality_phi2.goal with
        fits := fun _ w => (2 ≤ w.a ∧ 3 ≤ w.b) ∨ (3 ≤ w.a ∧ 2 ≤ w.b) } := by
  unfold MobilityMatters.Survey.ExplorationLuminous.Models.parts_grid_async_stop_chirality_phi2
  (simp only [memory_oblivious, memory_fsta, memory_fcom, memory_lights,
      chirality_none, chirality_common, exclusivity_towers, exclusivity_exclusive,
      faults_none, faults_crash, faults_weakByzantine, faults_strongByzantine,
      frameConsistency_perRound, frameConsistency_perRobot]) <;> rfl

/-- The composed model of the variant `grid_async_stop_chirality_phi2` of `exploration-luminous` is the old engine's (`Assemble.GridEgo.assemble`), restricted to
the instances of the source's condition `fits` (GR4, hub task 375). -/
theorem exploration_luminous.model_grid_async_stop_chirality_phi2_eq_assemble :
    MobilityMatters.Survey.ExplorationLuminous.Models.model_grid_async_stop_chirality_phi2 =
      { Assemble.GridEgo.assemble MobilityMatters.Survey.ExplorationLuminous.Models.axes_grid_async_stop_chirality_phi2 MobilityMatters.Survey.ExplorationLuminous.Models.goal_grid_async_stop_chirality_phi2 true with
        admits := fun alg w => MobilityMatters.Survey.ExplorationLuminous.Models.parts_grid_async_stop_chirality_phi2.fits alg.1.team w ∧
          (Assemble.GridEgo.assemble MobilityMatters.Survey.ExplorationLuminous.Models.axes_grid_async_stop_chirality_phi2 MobilityMatters.Survey.ExplorationLuminous.Models.goal_grid_async_stop_chirality_phi2 true).admits alg w } := by
  unfold MobilityMatters.Survey.ExplorationLuminous.Models.model_grid_async_stop_chirality_phi2
  rw [exploration_luminous.parts_grid_async_stop_chirality_phi2_eq]
  exact assemble_withFits_eq_gridEgo MobilityMatters.Survey.ExplorationLuminous.Models.axes_grid_async_stop_chirality_phi2
    MobilityMatters.Survey.ExplorationLuminous.Models.goal_grid_async_stop_chirality_phi2 true _ rfl rfl

/-- The meanings of the assumptions of the variant `grid_async_stop_phi2` of `exploration-luminous` are the ones the old
engine reads off its axes, with the source's instance condition `fits` (engine finding
GR4, hub task 375). -/
theorem exploration_luminous.parts_grid_async_stop_phi2_eq :
    MobilityMatters.Survey.ExplorationLuminous.Models.parts_grid_async_stop_phi2 =
      { gridEgoParts MobilityMatters.Survey.ExplorationLuminous.Models.axes_grid_async_stop_phi2
          MobilityMatters.Survey.ExplorationLuminous.Models.goal_grid_async_stop_phi2.family
          MobilityMatters.Survey.ExplorationLuminous.Models.goal_grid_async_stop_phi2.goal with
        fits := fun _ w => (2 ≤ w.a ∧ 3 ≤ w.b) ∨ (3 ≤ w.a ∧ 2 ≤ w.b) } := by
  unfold MobilityMatters.Survey.ExplorationLuminous.Models.parts_grid_async_stop_phi2
  (simp only [memory_oblivious, memory_fsta, memory_fcom, memory_lights,
      chirality_none, chirality_common, exclusivity_towers, exclusivity_exclusive,
      faults_none, faults_crash, faults_weakByzantine, faults_strongByzantine,
      frameConsistency_perRound, frameConsistency_perRobot]) <;> rfl

/-- The composed model of the variant `grid_async_stop_phi2` of `exploration-luminous` is the old engine's (`Assemble.GridEgo.assemble`), restricted to
the instances of the source's condition `fits` (GR4, hub task 375). -/
theorem exploration_luminous.model_grid_async_stop_phi2_eq_assemble :
    MobilityMatters.Survey.ExplorationLuminous.Models.model_grid_async_stop_phi2 =
      { Assemble.GridEgo.assemble MobilityMatters.Survey.ExplorationLuminous.Models.axes_grid_async_stop_phi2 MobilityMatters.Survey.ExplorationLuminous.Models.goal_grid_async_stop_phi2 true with
        admits := fun alg w => MobilityMatters.Survey.ExplorationLuminous.Models.parts_grid_async_stop_phi2.fits alg.1.team w ∧
          (Assemble.GridEgo.assemble MobilityMatters.Survey.ExplorationLuminous.Models.axes_grid_async_stop_phi2 MobilityMatters.Survey.ExplorationLuminous.Models.goal_grid_async_stop_phi2 true).admits alg w } := by
  unfold MobilityMatters.Survey.ExplorationLuminous.Models.model_grid_async_stop_phi2
  rw [exploration_luminous.parts_grid_async_stop_phi2_eq]
  exact assemble_withFits_eq_gridEgo MobilityMatters.Survey.ExplorationLuminous.Models.axes_grid_async_stop_phi2
    MobilityMatters.Survey.ExplorationLuminous.Models.goal_grid_async_stop_phi2 true _ rfl rfl

/-- The meanings of the assumptions of the variant `grid_fsync_perpetual` of `exploration-luminous` are the ones the old
engine reads off its axes, with the variant's own goal (`GRID_EGO_GOAL`, hub task #154 P1) and instance condition `fits` (GR4, hub task 375). -/
theorem exploration_luminous.parts_grid_fsync_perpetual_eq :
    MobilityMatters.Survey.ExplorationLuminous.Models.parts_grid_fsync_perpetual =
      { gridEgoParts MobilityMatters.Survey.ExplorationLuminous.Models.axes_grid_fsync_perpetual
          MobilityMatters.Survey.ExplorationLuminous.Models.goal_grid_fsync_perpetual.family
          MobilityMatters.Survey.ExplorationLuminous.Models.goal_grid_fsync_perpetual.goal with
        goal := Assemble.GraphRobots.Assumptions.Family.Goal.ExplorationLuminous.ExclusivePerpetual.meaning
        fits := fun k w => k ≤ w.a ∧ k ≤ w.b
      } := by
  unfold MobilityMatters.Survey.ExplorationLuminous.Models.parts_grid_fsync_perpetual
  (simp only [memory_oblivious, memory_fsta, memory_fcom, memory_lights,
      chirality_none, chirality_common, exclusivity_towers, exclusivity_exclusive,
      faults_none, faults_crash, faults_weakByzantine, faults_strongByzantine,
      frameConsistency_perRound, frameConsistency_perRobot]) <;> rfl

/-- The meanings of the assumptions of the variant `grid_fsync_stop_chirality_phi2` of `exploration-luminous` are the ones the old
engine reads off its axes (each value file's plain reading is the old engine's guarded one
at that value: the value theorems above). -/
theorem exploration_luminous.parts_grid_fsync_stop_chirality_phi2_eq :
    MobilityMatters.Survey.ExplorationLuminous.Models.parts_grid_fsync_stop_chirality_phi2 =
      gridEgoParts MobilityMatters.Survey.ExplorationLuminous.Models.axes_grid_fsync_stop_chirality_phi2
        MobilityMatters.Survey.ExplorationLuminous.Models.goal_grid_fsync_stop_chirality_phi2.family
        MobilityMatters.Survey.ExplorationLuminous.Models.goal_grid_fsync_stop_chirality_phi2.goal := by
  unfold MobilityMatters.Survey.ExplorationLuminous.Models.parts_grid_fsync_stop_chirality_phi2
  (simp only [memory_oblivious, memory_fsta, memory_fcom, memory_lights,
      chirality_none, chirality_common, exclusivity_towers, exclusivity_exclusive,
      faults_none, faults_crash, faults_weakByzantine, faults_strongByzantine,
      frameConsistency_perRound, frameConsistency_perRobot]) <;> rfl

/-- The composed model of the variant `grid_fsync_stop_chirality_phi2` of `exploration-luminous` is the old engine's (`Assemble.GridEgo.assemble`). -/
theorem exploration_luminous.model_grid_fsync_stop_chirality_phi2_eq_assemble :
    MobilityMatters.Survey.ExplorationLuminous.Models.model_grid_fsync_stop_chirality_phi2 =
      Assemble.GridEgo.assemble MobilityMatters.Survey.ExplorationLuminous.Models.axes_grid_fsync_stop_chirality_phi2
        MobilityMatters.Survey.ExplorationLuminous.Models.goal_grid_fsync_stop_chirality_phi2 true := by
  unfold MobilityMatters.Survey.ExplorationLuminous.Models.model_grid_fsync_stop_chirality_phi2
  rw [exploration_luminous.parts_grid_fsync_stop_chirality_phi2_eq]
  exact (assemble_eq_gridEgo MobilityMatters.Survey.ExplorationLuminous.Models.axes_grid_fsync_stop_chirality_phi2
    MobilityMatters.Survey.ExplorationLuminous.Models.goal_grid_fsync_stop_chirality_phi2 true rfl rfl).symm

/-- The meanings of the assumptions of the variant `ring_oblivious_async_stop` of `exploration-luminous` are the ones the old
engine reads off its axes (each value file's plain reading is the old engine's guarded one
at that value: the value theorems above). -/
theorem exploration_luminous.parts_ring_oblivious_async_stop_eq :
    MobilityMatters.Survey.ExplorationLuminous.Models.parts_ring_oblivious_async_stop =
      ringParts MobilityMatters.Survey.ExplorationLuminous.Models.axes_ring_oblivious_async_stop
        MobilityMatters.Survey.ExplorationLuminous.Models.goal_ring_oblivious_async_stop.family
        MobilityMatters.Survey.ExplorationLuminous.Models.goal_ring_oblivious_async_stop.goal := by
  unfold MobilityMatters.Survey.ExplorationLuminous.Models.parts_ring_oblivious_async_stop
  (simp only [memory_oblivious, memory_fsta, memory_fcom, memory_lights,
      chirality_none, chirality_common, exclusivity_towers, exclusivity_exclusive,
      faults_none, faults_crash, faults_weakByzantine, faults_strongByzantine,
      frameConsistency_perRound, frameConsistency_perRobot]) <;> rfl

/-- The composed model of the variant `ring_oblivious_async_stop` of `exploration-luminous` is the old engine's. -/
theorem exploration_luminous.model_ring_oblivious_async_stop_eq_assemble :
    MobilityMatters.Survey.ExplorationLuminous.Models.model_ring_oblivious_async_stop =
      assemble MobilityMatters.Survey.ExplorationLuminous.Models.axes_ring_oblivious_async_stop
        MobilityMatters.Survey.ExplorationLuminous.Models.goal_ring_oblivious_async_stop := by
  unfold MobilityMatters.Survey.ExplorationLuminous.Models.model_ring_oblivious_async_stop
  rw [exploration_luminous.parts_ring_oblivious_async_stop_eq]
  exact (assemble_eq_ring MobilityMatters.Survey.ExplorationLuminous.Models.axes_ring_oblivious_async_stop
    MobilityMatters.Survey.ExplorationLuminous.Models.goal_ring_oblivious_async_stop rfl rfl).symm

/-- The meanings of the assumptions of the variant `triangular_fsync_perpetual` of `exploration-luminous` are the ones the old
engine reads off its axes (each value file's plain reading is the old engine's guarded one
at that value: the value theorems above). -/
theorem exploration_luminous.parts_triangular_fsync_perpetual_eq :
    MobilityMatters.Survey.ExplorationLuminous.Models.parts_triangular_fsync_perpetual =
      triParts MobilityMatters.Survey.ExplorationLuminous.Models.axes_triangular_fsync_perpetual
        MobilityMatters.Survey.ExplorationLuminous.Models.goal_triangular_fsync_perpetual.family
        MobilityMatters.Survey.ExplorationLuminous.Models.goal_triangular_fsync_perpetual.goal := by
  unfold MobilityMatters.Survey.ExplorationLuminous.Models.parts_triangular_fsync_perpetual
  (simp only [memory_oblivious, memory_fsta, memory_fcom, memory_lights,
      chirality_none, chirality_common, exclusivity_towers, exclusivity_exclusive,
      faults_none, faults_crash, faults_weakByzantine, faults_strongByzantine,
      frameConsistency_perRound, frameConsistency_perRobot]) <;> rfl

/-- The composed model of the variant `triangular_fsync_perpetual` of `exploration-luminous` is the old engine's. -/
theorem exploration_luminous.model_triangular_fsync_perpetual_eq_assemble :
    MobilityMatters.Survey.ExplorationLuminous.Models.model_triangular_fsync_perpetual =
      assemble MobilityMatters.Survey.ExplorationLuminous.Models.axes_triangular_fsync_perpetual
        MobilityMatters.Survey.ExplorationLuminous.Models.goal_triangular_fsync_perpetual := by
  unfold MobilityMatters.Survey.ExplorationLuminous.Models.model_triangular_fsync_perpetual
  rw [exploration_luminous.parts_triangular_fsync_perpetual_eq]
  exact (assemble_eq_triangular MobilityMatters.Survey.ExplorationLuminous.Models.axes_triangular_fsync_perpetual
    MobilityMatters.Survey.ExplorationLuminous.Models.goal_triangular_fsync_perpetual rfl rfl).symm

/-- The meanings of the assumptions of the variant `triangular_fsync_perpetual_chirality_phi2` of `exploration-luminous` are the ones the old
engine reads off its axes (each value file's plain reading is the old engine's guarded one
at that value: the value theorems above). -/
theorem exploration_luminous.parts_triangular_fsync_perpetual_chirality_phi2_eq :
    MobilityMatters.Survey.ExplorationLuminous.Models.parts_triangular_fsync_perpetual_chirality_phi2 =
      triParts MobilityMatters.Survey.ExplorationLuminous.Models.axes_triangular_fsync_perpetual_chirality_phi2
        MobilityMatters.Survey.ExplorationLuminous.Models.goal_triangular_fsync_perpetual_chirality_phi2.family
        MobilityMatters.Survey.ExplorationLuminous.Models.goal_triangular_fsync_perpetual_chirality_phi2.goal := by
  unfold MobilityMatters.Survey.ExplorationLuminous.Models.parts_triangular_fsync_perpetual_chirality_phi2
  (simp only [memory_oblivious, memory_fsta, memory_fcom, memory_lights,
      chirality_none, chirality_common, exclusivity_towers, exclusivity_exclusive,
      faults_none, faults_crash, faults_weakByzantine, faults_strongByzantine,
      frameConsistency_perRound, frameConsistency_perRobot]) <;> rfl

/-- The composed model of the variant `triangular_fsync_perpetual_chirality_phi2` of `exploration-luminous` is the old engine's. -/
theorem exploration_luminous.model_triangular_fsync_perpetual_chirality_phi2_eq_assemble :
    MobilityMatters.Survey.ExplorationLuminous.Models.model_triangular_fsync_perpetual_chirality_phi2 =
      assemble MobilityMatters.Survey.ExplorationLuminous.Models.axes_triangular_fsync_perpetual_chirality_phi2
        MobilityMatters.Survey.ExplorationLuminous.Models.goal_triangular_fsync_perpetual_chirality_phi2 := by
  unfold MobilityMatters.Survey.ExplorationLuminous.Models.model_triangular_fsync_perpetual_chirality_phi2
  rw [exploration_luminous.parts_triangular_fsync_perpetual_chirality_phi2_eq]
  exact (assemble_eq_triangular MobilityMatters.Survey.ExplorationLuminous.Models.axes_triangular_fsync_perpetual_chirality_phi2
    MobilityMatters.Survey.ExplorationLuminous.Models.goal_triangular_fsync_perpetual_chirality_phi2 rfl rfl).symm

/-- The meanings of the assumptions of the variant `grid` of `oblivious-exploration` are the ones the old
engine reads off its axes (each value file's plain reading is the old engine's guarded one
at that value: the value theorems above). -/
theorem oblivious_exploration.parts_grid_eq :
    MobilityMatters.Survey.ObliviousExploration.Models.parts_grid =
      gridWholeViewParts MobilityMatters.Survey.ObliviousExploration.Models.axes_grid
        MobilityMatters.Survey.ObliviousExploration.Models.goal_grid.family
        MobilityMatters.Survey.ObliviousExploration.Models.goal_grid.goal := by
  unfold MobilityMatters.Survey.ObliviousExploration.Models.parts_grid
  (simp only [memory_oblivious, memory_fsta, memory_fcom, memory_lights,
      chirality_none, chirality_common, exclusivity_towers, exclusivity_exclusive,
      faults_none, faults_crash, faults_weakByzantine, faults_strongByzantine,
      frameConsistency_perRound, frameConsistency_perRobot]) <;> rfl

/-- The composed model of the variant `grid` of `oblivious-exploration` is the old engine's (`Assemble.ObliviousGridFull.assemble`). -/
theorem oblivious_exploration.model_grid_eq_assemble :
    MobilityMatters.Survey.ObliviousExploration.Models.model_grid =
      Assemble.ObliviousGridFull.assemble MobilityMatters.Survey.ObliviousExploration.Models.axes_grid
        MobilityMatters.Survey.ObliviousExploration.Models.goal_grid := by
  unfold MobilityMatters.Survey.ObliviousExploration.Models.model_grid
  rw [oblivious_exploration.parts_grid_eq]
  exact (assemble_eq_gridWholeView MobilityMatters.Survey.ObliviousExploration.Models.axes_grid
    MobilityMatters.Survey.ObliviousExploration.Models.goal_grid rfl rfl).symm

/-- The meanings of the assumptions of the variant `ring` of `oblivious-exploration` are the ones the old
engine reads off its axes (each value file's plain reading is the old engine's guarded one
at that value: the value theorems above). -/
theorem oblivious_exploration.parts_ring_eq :
    MobilityMatters.Survey.ObliviousExploration.Models.parts_ring =
      wholeViewParts MobilityMatters.Survey.ObliviousExploration.Models.axes_ring
        MobilityMatters.Survey.ObliviousExploration.Models.goal_ring.family
        MobilityMatters.Survey.ObliviousExploration.Models.goal_ring.goal := by
  unfold MobilityMatters.Survey.ObliviousExploration.Models.parts_ring
  (simp only [memory_oblivious, memory_fsta, memory_fcom, memory_lights,
      chirality_none, chirality_common, exclusivity_towers, exclusivity_exclusive,
      faults_none, faults_crash, faults_weakByzantine, faults_strongByzantine,
      frameConsistency_perRound, frameConsistency_perRobot]) <;> rfl

/-- The composed model of the variant `ring` of `oblivious-exploration` is the old engine's. -/
theorem oblivious_exploration.model_ring_eq_assemble :
    MobilityMatters.Survey.ObliviousExploration.Models.model_ring =
      assemble MobilityMatters.Survey.ObliviousExploration.Models.axes_ring
        MobilityMatters.Survey.ObliviousExploration.Models.goal_ring := by
  unfold MobilityMatters.Survey.ObliviousExploration.Models.model_ring
  rw [oblivious_exploration.parts_ring_eq]
  exact (assemble_eq_ringWholeView MobilityMatters.Survey.ObliviousExploration.Models.axes_ring
    MobilityMatters.Survey.ObliviousExploration.Models.goal_ring rfl rfl).symm

/-- The meanings of the assumptions of the variant `ring_exclusive_perpetual` of `oblivious-exploration` are the ones the old
engine reads off its axes (each value file's plain reading is the old engine's guarded one
at that value: the value theorems above). -/
theorem oblivious_exploration.parts_ring_exclusive_perpetual_eq :
    MobilityMatters.Survey.ObliviousExploration.Models.parts_ring_exclusive_perpetual =
      wholeViewParts MobilityMatters.Survey.ObliviousExploration.Models.axes_ring_exclusive_perpetual
        MobilityMatters.Survey.ObliviousExploration.Models.goal_ring_exclusive_perpetual.family
        MobilityMatters.Survey.ObliviousExploration.Models.goal_ring_exclusive_perpetual.goal := by
  unfold MobilityMatters.Survey.ObliviousExploration.Models.parts_ring_exclusive_perpetual
  (simp only [memory_oblivious, memory_fsta, memory_fcom, memory_lights,
      chirality_none, chirality_common, exclusivity_towers, exclusivity_exclusive,
      faults_none, faults_crash, faults_weakByzantine, faults_strongByzantine,
      frameConsistency_perRound, frameConsistency_perRobot]) <;> rfl

/-- The composed model of the variant `ring_exclusive_perpetual` of `oblivious-exploration` is the old engine's. -/
theorem oblivious_exploration.model_ring_exclusive_perpetual_eq_assemble :
    MobilityMatters.Survey.ObliviousExploration.Models.model_ring_exclusive_perpetual =
      assemble MobilityMatters.Survey.ObliviousExploration.Models.axes_ring_exclusive_perpetual
        MobilityMatters.Survey.ObliviousExploration.Models.goal_ring_exclusive_perpetual := by
  unfold MobilityMatters.Survey.ObliviousExploration.Models.model_ring_exclusive_perpetual
  rw [oblivious_exploration.parts_ring_exclusive_perpetual_eq]
  exact (assemble_eq_ringWholeView MobilityMatters.Survey.ObliviousExploration.Models.axes_ring_exclusive_perpetual
    MobilityMatters.Survey.ObliviousExploration.Models.goal_ring_exclusive_perpetual rfl rfl).symm

/-- The meanings of the assumptions of the variant `ring_ssync` of `oblivious-exploration` are the ones the old
engine reads off its axes (each value file's plain reading is the old engine's guarded one
at that value: the value theorems above). -/
theorem oblivious_exploration.parts_ring_ssync_eq :
    MobilityMatters.Survey.ObliviousExploration.Models.parts_ring_ssync =
      wholeViewParts MobilityMatters.Survey.ObliviousExploration.Models.axes_ring_ssync
        MobilityMatters.Survey.ObliviousExploration.Models.goal_ring_ssync.family
        MobilityMatters.Survey.ObliviousExploration.Models.goal_ring_ssync.goal := by
  unfold MobilityMatters.Survey.ObliviousExploration.Models.parts_ring_ssync
  (simp only [memory_oblivious, memory_fsta, memory_fcom, memory_lights,
      chirality_none, chirality_common, exclusivity_towers, exclusivity_exclusive,
      faults_none, faults_crash, faults_weakByzantine, faults_strongByzantine,
      frameConsistency_perRound, frameConsistency_perRobot]) <;> rfl

/-- The composed model of the variant `ring_ssync` of `oblivious-exploration` is the old engine's. -/
theorem oblivious_exploration.model_ring_ssync_eq_assemble :
    MobilityMatters.Survey.ObliviousExploration.Models.model_ring_ssync =
      assemble MobilityMatters.Survey.ObliviousExploration.Models.axes_ring_ssync
        MobilityMatters.Survey.ObliviousExploration.Models.goal_ring_ssync := by
  unfold MobilityMatters.Survey.ObliviousExploration.Models.model_ring_ssync
  rw [oblivious_exploration.parts_ring_ssync_eq]
  exact (assemble_eq_ringWholeView MobilityMatters.Survey.ObliviousExploration.Models.axes_ring_ssync
    MobilityMatters.Survey.ObliviousExploration.Models.goal_ring_ssync rfl rfl).symm

end MobilityMatters.Assemble.GraphRobots.SplitCheck
