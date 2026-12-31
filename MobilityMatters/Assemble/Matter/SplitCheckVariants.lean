module

public import MobilityMatters.Assemble.Matter.SplitCheck
public import MobilityMatters.Survey.AlignmentAmoebots.Models.Stochastic
public import MobilityMatters.Survey.BridgingAmoebots.Models.Stochastic
public import MobilityMatters.Survey.CentralisedTransformations.Models.Rotation
public import MobilityMatters.Survey.CentralisedTransformations.Models.Sliding
public import MobilityMatters.Survey.CoatingAmoebots.Models.Silbot
public import MobilityMatters.Survey.CoatingAmoebots.Models.Universal
public import MobilityMatters.Survey.CompressionAmoebots.Models.Stochastic
public import MobilityMatters.Survey.ConvexHullAmoebots.Models.Basic
public import MobilityMatters.Survey.EnergyDistributionAmoebots.Models.Unfair
public import MobilityMatters.Survey.HybridShapeFormation.Models.Planar
public import MobilityMatters.Survey.HybridShapeFormation.Models.Space
public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.Asynchronous
public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.ChiralityNoHoles
public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.DeterministicChirality
public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.DeterministicNone
public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.ObliviousDirection
public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.RandomizedChirality
public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.RandomizedStationary
public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.SelfStabilising
public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.SequentialStationary
public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.Silbot
public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.SilbotHoles
public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.StationaryChirality
public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.StationaryDirection
public import MobilityMatters.Survey.ScatteringAmoebots.Models.EventDriven
public import MobilityMatters.Survey.ScatteringAmoebots.Models.Silbot
public import MobilityMatters.Survey.SeparationAmoebots.Models.Stochastic
public import MobilityMatters.Survey.ShapeFormationAmoebots.Models.Deterministic
public import MobilityMatters.Survey.ShapeFormationAmoebots.Models.SilbotChirality
public import MobilityMatters.Survey.ShapeFormationAmoebots.Models.SilbotLine
public import MobilityMatters.Survey.ShapeFormationAmoebots.Models.Universal

@[expose] public section

/-!
# The split of the programmable-matter engine by assumption: the variants

GENERATED FILE, by `scripts/generate_models.py`

For every variant of the matter families, the model composed from the files of its own
assumptions **is** the model the old engine assembles from the variant's axes:
`model_<v> = assembleT axes_<v> familyGoal` (`Assemble/MatterTeam.lean`), by the generic
equalities of `SplitCheck.lean` (the old assembler is the new one at the parts of the old
values, for every axes) and `parts_<v> = partsOf axes_<v> familyGoal` (`rfl`).  Nothing
imports this file but the root.
-/

namespace MobilityMatters.Assemble.Matter.SplitCheck

/-- The meanings of the assumptions of the variant `stochastic` of `alignment-amoebots` are the ones the old
engine reads off its axes. -/
theorem alignment_amoebots.parts_stochastic_eq :
    MobilityMatters.Survey.AlignmentAmoebots.Models.parts_stochastic = partsOf MobilityMatters.Survey.AlignmentAmoebots.Models.axes_stochastic MobilityMatters.Survey.AlignmentAmoebots.Models.familyGoal := rfl

/-- The composed model of the variant `stochastic` of `alignment-amoebots` is the old engine's. -/
theorem alignment_amoebots.model_stochastic_eq_assemble :
    MobilityMatters.Survey.AlignmentAmoebots.Models.model_stochastic =
      assembleT MobilityMatters.Survey.AlignmentAmoebots.Models.axes_stochastic MobilityMatters.Survey.AlignmentAmoebots.Models.familyGoal := by
  rw [assembleT_eq_amoebot _ _ (by decide) (by decide)]
  rfl

/-- The meanings of the assumptions of the variant `stochastic` of `bridging-amoebots` are the ones the old
engine reads off its axes. -/
theorem bridging_amoebots.parts_stochastic_eq :
    MobilityMatters.Survey.BridgingAmoebots.Models.parts_stochastic = partsOf MobilityMatters.Survey.BridgingAmoebots.Models.axes_stochastic MobilityMatters.Survey.BridgingAmoebots.Models.familyGoal := rfl

/-- The composed model of the variant `stochastic` of `bridging-amoebots` is the old engine's. -/
theorem bridging_amoebots.model_stochastic_eq_assemble :
    MobilityMatters.Survey.BridgingAmoebots.Models.model_stochastic =
      assembleT MobilityMatters.Survey.BridgingAmoebots.Models.axes_stochastic MobilityMatters.Survey.BridgingAmoebots.Models.familyGoal := by
  rw [assembleT_eq_amoebot _ _ (by decide) (by decide)]
  rfl

/-- The meanings of the assumptions of the variant `rotation` of `centralised-transformations` are the ones the old
engine reads off its axes. -/
theorem centralised_transformations.parts_rotation_eq :
    MobilityMatters.Survey.CentralisedTransformations.Models.parts_rotation = centralPartsOf MobilityMatters.Survey.CentralisedTransformations.Models.axes_rotation := rfl

/-- The composed model of the variant `rotation` of `centralised-transformations` is the old engine's. -/
theorem centralised_transformations.model_rotation_eq_assemble :
    MobilityMatters.Survey.CentralisedTransformations.Models.model_rotation =
      assembleT MobilityMatters.Survey.CentralisedTransformations.Models.axes_rotation MobilityMatters.Survey.CentralisedTransformations.Models.familyGoal := by
  rw [assembleT_eq_centralised _ _ rfl]
  rfl

/-- The meanings of the assumptions of the variant `sliding` of `centralised-transformations` are the ones the old
engine reads off its axes. -/
theorem centralised_transformations.parts_sliding_eq :
    MobilityMatters.Survey.CentralisedTransformations.Models.parts_sliding = centralPartsOf MobilityMatters.Survey.CentralisedTransformations.Models.axes_sliding := rfl

/-- The composed model of the variant `sliding` of `centralised-transformations` is the old engine's. -/
theorem centralised_transformations.model_sliding_eq_assemble :
    MobilityMatters.Survey.CentralisedTransformations.Models.model_sliding =
      assembleT MobilityMatters.Survey.CentralisedTransformations.Models.axes_sliding MobilityMatters.Survey.CentralisedTransformations.Models.familyGoal := by
  rw [assembleT_eq_centralised _ _ rfl]
  rfl

/-- The meanings of the assumptions of the variant `silbot` of `coating-amoebots` are the ones the old
engine reads off its axes; its model is the SILBOT engine's (hub task 145), so it
has no model equality. -/
theorem coating_amoebots.parts_silbot_eq :
    MobilityMatters.Survey.CoatingAmoebots.Models.parts_silbot = partsOf MobilityMatters.Survey.CoatingAmoebots.Models.axes_silbot MobilityMatters.Survey.CoatingAmoebots.Models.familyGoal := rfl

/-- The meanings of the assumptions of the variant `universal` of `coating-amoebots` are the ones the old
engine reads off its axes. -/
theorem coating_amoebots.parts_universal_eq :
    MobilityMatters.Survey.CoatingAmoebots.Models.parts_universal = partsOf MobilityMatters.Survey.CoatingAmoebots.Models.axes_universal MobilityMatters.Survey.CoatingAmoebots.Models.familyGoal := rfl

/-- The composed model of the variant `universal` of `coating-amoebots` is the old engine's. -/
theorem coating_amoebots.model_universal_eq_assemble :
    MobilityMatters.Survey.CoatingAmoebots.Models.model_universal =
      assembleT MobilityMatters.Survey.CoatingAmoebots.Models.axes_universal MobilityMatters.Survey.CoatingAmoebots.Models.familyGoal := by
  rw [assembleT_eq_amoebot _ _ (by decide) (by decide)]
  rfl

/-- The meanings of the assumptions of the variant `stochastic` of `compression-amoebots` are the ones the old
engine reads off its axes. -/
theorem compression_amoebots.parts_stochastic_eq :
    MobilityMatters.Survey.CompressionAmoebots.Models.parts_stochastic = partsOf MobilityMatters.Survey.CompressionAmoebots.Models.axes_stochastic MobilityMatters.Survey.CompressionAmoebots.Models.familyGoal := rfl

/-- The composed model of the variant `stochastic` of `compression-amoebots` is the old engine's. -/
theorem compression_amoebots.model_stochastic_eq_assemble :
    MobilityMatters.Survey.CompressionAmoebots.Models.model_stochastic =
      assembleT MobilityMatters.Survey.CompressionAmoebots.Models.axes_stochastic MobilityMatters.Survey.CompressionAmoebots.Models.familyGoal := by
  rw [assembleT_eq_amoebot _ _ (by decide) (by decide)]
  rfl

/-- The meanings of the assumptions of the variant `basic` of `convex-hull-amoebots` are the ones the old
engine reads off its axes. -/
theorem convex_hull_amoebots.parts_basic_eq :
    MobilityMatters.Survey.ConvexHullAmoebots.Models.parts_basic = partsOf MobilityMatters.Survey.ConvexHullAmoebots.Models.axes_basic MobilityMatters.Survey.ConvexHullAmoebots.Models.familyGoal := rfl

/-- The composed model of the variant `basic` of `convex-hull-amoebots` is the old engine's. -/
theorem convex_hull_amoebots.model_basic_eq_assemble :
    MobilityMatters.Survey.ConvexHullAmoebots.Models.model_basic =
      assembleT MobilityMatters.Survey.ConvexHullAmoebots.Models.axes_basic MobilityMatters.Survey.ConvexHullAmoebots.Models.familyGoal := by
  rw [assembleT_eq_amoebot _ _ (by decide) (by decide)]
  rfl

/-- The meanings of the assumptions of the variant `unfair` of `energy-distribution-amoebots` are the ones the old
engine reads off its axes. -/
theorem energy_distribution_amoebots.parts_unfair_eq :
    MobilityMatters.Survey.EnergyDistributionAmoebots.Models.parts_unfair = partsOf MobilityMatters.Survey.EnergyDistributionAmoebots.Models.axes_unfair MobilityMatters.Survey.EnergyDistributionAmoebots.Models.familyGoal := rfl

/-- The composed model of the variant `unfair` of `energy-distribution-amoebots` is the old engine's. -/
theorem energy_distribution_amoebots.model_unfair_eq_assemble :
    MobilityMatters.Survey.EnergyDistributionAmoebots.Models.model_unfair =
      assembleT MobilityMatters.Survey.EnergyDistributionAmoebots.Models.axes_unfair MobilityMatters.Survey.EnergyDistributionAmoebots.Models.familyGoal := by
  rw [assembleT_eq_amoebot _ _ (by decide) (by decide)]
  rfl

/-- The meanings of the assumptions of the variant `planar` of `hybrid-shape-formation` are the ones the old
engine reads off its axes. -/
theorem hybrid_shape_formation.parts_planar_eq :
    MobilityMatters.Survey.HybridShapeFormation.Models.parts_planar = partsOf MobilityMatters.Survey.HybridShapeFormation.Models.axes_planar MobilityMatters.Survey.HybridShapeFormation.Models.familyGoal := rfl

/-- The composed model of the variant `planar` of `hybrid-shape-formation` is the old engine's. -/
theorem hybrid_shape_formation.model_planar_eq_assemble :
    MobilityMatters.Survey.HybridShapeFormation.Models.model_planar =
      assembleT MobilityMatters.Survey.HybridShapeFormation.Models.axes_planar MobilityMatters.Survey.HybridShapeFormation.Models.familyGoal := by
  rw [assembleT_eq_amoebot _ _ (by decide) (by decide)]
  rfl

/-- The meanings of the assumptions of the variant `space` of `hybrid-shape-formation` are the ones the old
engine reads off its axes. -/
theorem hybrid_shape_formation.parts_space_eq :
    MobilityMatters.Survey.HybridShapeFormation.Models.parts_space = partsOf MobilityMatters.Survey.HybridShapeFormation.Models.axes_space MobilityMatters.Survey.HybridShapeFormation.Models.familyGoal := rfl

/-- The composed model of the variant `space` of `hybrid-shape-formation` is the old engine's. -/
theorem hybrid_shape_formation.model_space_eq_assemble :
    MobilityMatters.Survey.HybridShapeFormation.Models.model_space =
      assembleT MobilityMatters.Survey.HybridShapeFormation.Models.axes_space MobilityMatters.Survey.HybridShapeFormation.Models.familyGoal := by
  rw [assembleT_eq_amoebot _ _ (by decide) (by decide)]
  rfl

/-- The meanings of the assumptions of the variant `asynchronous` of `leader-election-amoebots` are the ones the old
engine reads off its axes. -/
theorem leader_election_amoebots.parts_asynchronous_eq :
    MobilityMatters.Survey.LeaderElectionAmoebots.Models.parts_asynchronous = partsOf MobilityMatters.Survey.LeaderElectionAmoebots.Models.axes_asynchronous MobilityMatters.Survey.LeaderElectionAmoebots.Models.familyGoal := rfl

/-- The composed model of the variant `asynchronous` of `leader-election-amoebots` is the old engine's. -/
theorem leader_election_amoebots.model_asynchronous_eq_assemble :
    MobilityMatters.Survey.LeaderElectionAmoebots.Models.model_asynchronous =
      assembleT MobilityMatters.Survey.LeaderElectionAmoebots.Models.axes_asynchronous MobilityMatters.Survey.LeaderElectionAmoebots.Models.familyGoal := by
  rw [assembleT_eq_amoebot_leaderElection _ _ rfl]
  rfl

/-- The meanings of the assumptions of the variant `chirality_no_holes` of `leader-election-amoebots` are the ones the old
engine reads off its axes. -/
theorem leader_election_amoebots.parts_chirality_no_holes_eq :
    MobilityMatters.Survey.LeaderElectionAmoebots.Models.parts_chirality_no_holes = partsOf MobilityMatters.Survey.LeaderElectionAmoebots.Models.axes_chirality_no_holes MobilityMatters.Survey.LeaderElectionAmoebots.Models.familyGoal := rfl

/-- The composed model of the variant `chirality_no_holes` of `leader-election-amoebots` is the old engine's. -/
theorem leader_election_amoebots.model_chirality_no_holes_eq_assemble :
    MobilityMatters.Survey.LeaderElectionAmoebots.Models.model_chirality_no_holes =
      assembleT MobilityMatters.Survey.LeaderElectionAmoebots.Models.axes_chirality_no_holes MobilityMatters.Survey.LeaderElectionAmoebots.Models.familyGoal := by
  rw [assembleT_eq_amoebot_leaderElection _ _ rfl]
  rfl

/-- The meanings of the assumptions of the variant `deterministic_chirality` of `leader-election-amoebots` are the ones the old
engine reads off its axes. -/
theorem leader_election_amoebots.parts_deterministic_chirality_eq :
    MobilityMatters.Survey.LeaderElectionAmoebots.Models.parts_deterministic_chirality = partsOf MobilityMatters.Survey.LeaderElectionAmoebots.Models.axes_deterministic_chirality MobilityMatters.Survey.LeaderElectionAmoebots.Models.familyGoal := rfl

/-- The composed model of the variant `deterministic_chirality` of `leader-election-amoebots` is the old engine's. -/
theorem leader_election_amoebots.model_deterministic_chirality_eq_assemble :
    MobilityMatters.Survey.LeaderElectionAmoebots.Models.model_deterministic_chirality =
      assembleT MobilityMatters.Survey.LeaderElectionAmoebots.Models.axes_deterministic_chirality MobilityMatters.Survey.LeaderElectionAmoebots.Models.familyGoal := by
  rw [assembleT_eq_amoebot_leaderElection _ _ rfl]
  rfl

/-- The meanings of the assumptions of the variant `deterministic_none` of `leader-election-amoebots` are the ones the old
engine reads off its axes. -/
theorem leader_election_amoebots.parts_deterministic_none_eq :
    MobilityMatters.Survey.LeaderElectionAmoebots.Models.parts_deterministic_none = partsOf MobilityMatters.Survey.LeaderElectionAmoebots.Models.axes_deterministic_none MobilityMatters.Survey.LeaderElectionAmoebots.Models.familyGoal := rfl

/-- The composed model of the variant `deterministic_none` of `leader-election-amoebots` is the old engine's. -/
theorem leader_election_amoebots.model_deterministic_none_eq_assemble :
    MobilityMatters.Survey.LeaderElectionAmoebots.Models.model_deterministic_none =
      assembleT MobilityMatters.Survey.LeaderElectionAmoebots.Models.axes_deterministic_none MobilityMatters.Survey.LeaderElectionAmoebots.Models.familyGoal := by
  rw [assembleT_eq_amoebot_leaderElection _ _ rfl]
  rfl

/-- The meanings of the assumptions of the variant `oblivious_direction` of `leader-election-amoebots` are the ones the old
engine reads off its axes. -/
theorem leader_election_amoebots.parts_oblivious_direction_eq :
    MobilityMatters.Survey.LeaderElectionAmoebots.Models.parts_oblivious_direction = partsOf MobilityMatters.Survey.LeaderElectionAmoebots.Models.axes_oblivious_direction MobilityMatters.Survey.LeaderElectionAmoebots.Models.familyGoal := rfl

/-- The composed model of the variant `oblivious_direction` of `leader-election-amoebots` is the old engine's. -/
theorem leader_election_amoebots.model_oblivious_direction_eq_assemble :
    MobilityMatters.Survey.LeaderElectionAmoebots.Models.model_oblivious_direction =
      assembleT MobilityMatters.Survey.LeaderElectionAmoebots.Models.axes_oblivious_direction MobilityMatters.Survey.LeaderElectionAmoebots.Models.familyGoal := by
  rw [assembleT_eq_amoebot_leaderElection _ _ rfl]
  rfl

/-- The meanings of the assumptions of the variant `randomized_chirality` of `leader-election-amoebots` are the ones the old
engine reads off its axes. -/
theorem leader_election_amoebots.parts_randomized_chirality_eq :
    MobilityMatters.Survey.LeaderElectionAmoebots.Models.parts_randomized_chirality = partsOf MobilityMatters.Survey.LeaderElectionAmoebots.Models.axes_randomized_chirality MobilityMatters.Survey.LeaderElectionAmoebots.Models.familyGoal := rfl

/-- The composed model of the variant `randomized_chirality` of `leader-election-amoebots` is the old engine's. -/
theorem leader_election_amoebots.model_randomized_chirality_eq_assemble :
    MobilityMatters.Survey.LeaderElectionAmoebots.Models.model_randomized_chirality =
      assembleT MobilityMatters.Survey.LeaderElectionAmoebots.Models.axes_randomized_chirality MobilityMatters.Survey.LeaderElectionAmoebots.Models.familyGoal := by
  rw [assembleT_eq_amoebot_leaderElection _ _ rfl]
  rfl

/-- The meanings of the assumptions of the variant `randomized_stationary` of `leader-election-amoebots` are the ones the old
engine reads off its axes. -/
theorem leader_election_amoebots.parts_randomized_stationary_eq :
    MobilityMatters.Survey.LeaderElectionAmoebots.Models.parts_randomized_stationary = partsOf MobilityMatters.Survey.LeaderElectionAmoebots.Models.axes_randomized_stationary MobilityMatters.Survey.LeaderElectionAmoebots.Models.familyGoal := rfl

/-- The composed model of the variant `randomized_stationary` of `leader-election-amoebots` is the old engine's. -/
theorem leader_election_amoebots.model_randomized_stationary_eq_assemble :
    MobilityMatters.Survey.LeaderElectionAmoebots.Models.model_randomized_stationary =
      assembleT MobilityMatters.Survey.LeaderElectionAmoebots.Models.axes_randomized_stationary MobilityMatters.Survey.LeaderElectionAmoebots.Models.familyGoal := by
  rw [assembleT_eq_amoebot_leaderElection _ _ rfl]
  rfl

/-- The meanings of the assumptions of the variant `self_stabilising` of `leader-election-amoebots` are the ones the old
engine reads off its axes. -/
theorem leader_election_amoebots.parts_self_stabilising_eq :
    MobilityMatters.Survey.LeaderElectionAmoebots.Models.parts_self_stabilising = partsOf MobilityMatters.Survey.LeaderElectionAmoebots.Models.axes_self_stabilising MobilityMatters.Survey.LeaderElectionAmoebots.Models.familyGoal := rfl

/-- The composed model of the variant `self_stabilising` of `leader-election-amoebots` is the old engine's. -/
theorem leader_election_amoebots.model_self_stabilising_eq_assemble :
    MobilityMatters.Survey.LeaderElectionAmoebots.Models.model_self_stabilising =
      assembleT MobilityMatters.Survey.LeaderElectionAmoebots.Models.axes_self_stabilising MobilityMatters.Survey.LeaderElectionAmoebots.Models.familyGoal := by
  rw [assembleT_eq_amoebot_leaderElection _ _ rfl]
  rfl

/-- The meanings of the assumptions of the variant `sequential_stationary` of `leader-election-amoebots` are the ones the old
engine reads off its axes. -/
theorem leader_election_amoebots.parts_sequential_stationary_eq :
    MobilityMatters.Survey.LeaderElectionAmoebots.Models.parts_sequential_stationary = partsOf MobilityMatters.Survey.LeaderElectionAmoebots.Models.axes_sequential_stationary MobilityMatters.Survey.LeaderElectionAmoebots.Models.familyGoal := rfl

/-- The composed model of the variant `sequential_stationary` of `leader-election-amoebots` is the old engine's. -/
theorem leader_election_amoebots.model_sequential_stationary_eq_assemble :
    MobilityMatters.Survey.LeaderElectionAmoebots.Models.model_sequential_stationary =
      assembleT MobilityMatters.Survey.LeaderElectionAmoebots.Models.axes_sequential_stationary MobilityMatters.Survey.LeaderElectionAmoebots.Models.familyGoal := by
  rw [assembleT_eq_amoebot_leaderElection _ _ rfl]
  rfl

/-- The meanings of the assumptions of the variant `silbot` of `leader-election-amoebots` are the ones the old
engine reads off its axes; its model is the SILBOT engine's (hub task 145), so it
has no model equality. -/
theorem leader_election_amoebots.parts_silbot_eq :
    MobilityMatters.Survey.LeaderElectionAmoebots.Models.parts_silbot = partsOf MobilityMatters.Survey.LeaderElectionAmoebots.Models.axes_silbot MobilityMatters.Survey.LeaderElectionAmoebots.Models.familyGoal := rfl

/-- The meanings of the assumptions of the variant `silbot_holes` of `leader-election-amoebots` are the ones the old
engine reads off its axes. -/
theorem leader_election_amoebots.parts_silbot_holes_eq :
    MobilityMatters.Survey.LeaderElectionAmoebots.Models.parts_silbot_holes = partsOf MobilityMatters.Survey.LeaderElectionAmoebots.Models.axes_silbot_holes MobilityMatters.Survey.LeaderElectionAmoebots.Models.familyGoal := rfl

/-- The composed model of the variant `silbot_holes` of `leader-election-amoebots` is the old engine's. -/
theorem leader_election_amoebots.model_silbot_holes_eq_assemble :
    MobilityMatters.Survey.LeaderElectionAmoebots.Models.model_silbot_holes =
      assembleT MobilityMatters.Survey.LeaderElectionAmoebots.Models.axes_silbot_holes MobilityMatters.Survey.LeaderElectionAmoebots.Models.familyGoal := by
  rw [assembleT_eq_amoebot_leaderElection _ _ rfl]
  rfl

/-- The meanings of the assumptions of the variant `stationary_chirality` of `leader-election-amoebots` are the ones the old
engine reads off its axes. -/
theorem leader_election_amoebots.parts_stationary_chirality_eq :
    MobilityMatters.Survey.LeaderElectionAmoebots.Models.parts_stationary_chirality = partsOf MobilityMatters.Survey.LeaderElectionAmoebots.Models.axes_stationary_chirality MobilityMatters.Survey.LeaderElectionAmoebots.Models.familyGoal := rfl

/-- The composed model of the variant `stationary_chirality` of `leader-election-amoebots` is the old engine's. -/
theorem leader_election_amoebots.model_stationary_chirality_eq_assemble :
    MobilityMatters.Survey.LeaderElectionAmoebots.Models.model_stationary_chirality =
      assembleT MobilityMatters.Survey.LeaderElectionAmoebots.Models.axes_stationary_chirality MobilityMatters.Survey.LeaderElectionAmoebots.Models.familyGoal := by
  rw [assembleT_eq_amoebot_leaderElection _ _ rfl]
  rfl

/-- The meanings of the assumptions of the variant `stationary_direction` of `leader-election-amoebots` are the ones the old
engine reads off its axes. -/
theorem leader_election_amoebots.parts_stationary_direction_eq :
    MobilityMatters.Survey.LeaderElectionAmoebots.Models.parts_stationary_direction = partsOf MobilityMatters.Survey.LeaderElectionAmoebots.Models.axes_stationary_direction MobilityMatters.Survey.LeaderElectionAmoebots.Models.familyGoal := rfl

/-- The composed model of the variant `stationary_direction` of `leader-election-amoebots` is the old engine's. -/
theorem leader_election_amoebots.model_stationary_direction_eq_assemble :
    MobilityMatters.Survey.LeaderElectionAmoebots.Models.model_stationary_direction =
      assembleT MobilityMatters.Survey.LeaderElectionAmoebots.Models.axes_stationary_direction MobilityMatters.Survey.LeaderElectionAmoebots.Models.familyGoal := by
  rw [assembleT_eq_amoebot_leaderElection _ _ rfl]
  rfl

/-- The meanings of the assumptions of the variant `event_driven` of `scattering-amoebots` are the ones the old
engine reads off its axes; its model is the SILBOT engine's (hub task 145), so it
has no model equality. -/
theorem scattering_amoebots.parts_event_driven_eq :
    MobilityMatters.Survey.ScatteringAmoebots.Models.parts_event_driven = partsOf MobilityMatters.Survey.ScatteringAmoebots.Models.axes_event_driven MobilityMatters.Survey.ScatteringAmoebots.Models.familyGoal := rfl

/-- The meanings of the assumptions of the variant `silbot` of `scattering-amoebots` are the ones the old
engine reads off its axes; its model is the SILBOT engine's (hub task 145), so it
has no model equality. -/
theorem scattering_amoebots.parts_silbot_eq :
    MobilityMatters.Survey.ScatteringAmoebots.Models.parts_silbot = partsOf MobilityMatters.Survey.ScatteringAmoebots.Models.axes_silbot MobilityMatters.Survey.ScatteringAmoebots.Models.familyGoal := rfl

/-- The meanings of the assumptions of the variant `stochastic` of `separation-amoebots` are the ones the old
engine reads off its axes. -/
theorem separation_amoebots.parts_stochastic_eq :
    MobilityMatters.Survey.SeparationAmoebots.Models.parts_stochastic = partsOf MobilityMatters.Survey.SeparationAmoebots.Models.axes_stochastic MobilityMatters.Survey.SeparationAmoebots.Models.familyGoal := rfl

/-- The composed model of the variant `stochastic` of `separation-amoebots` is the old engine's. -/
theorem separation_amoebots.model_stochastic_eq_assemble :
    MobilityMatters.Survey.SeparationAmoebots.Models.model_stochastic =
      assembleT MobilityMatters.Survey.SeparationAmoebots.Models.axes_stochastic MobilityMatters.Survey.SeparationAmoebots.Models.familyGoal := by
  rw [assembleT_eq_amoebot _ _ (by decide) (by decide)]
  rfl

/-- The meanings of the assumptions of the variant `deterministic` of `shape-formation-amoebots` are the ones the old
engine reads off its axes, with the variant's own goal (hub task 316). -/
theorem shape_formation_amoebots.parts_deterministic_eq :
    MobilityMatters.Survey.ShapeFormationAmoebots.Models.parts_deterministic = { partsOf MobilityMatters.Survey.ShapeFormationAmoebots.Models.axes_deterministic MobilityMatters.Survey.ShapeFormationAmoebots.Models.familyGoal with goal := Assemble.Matter.Assumptions.Goal.ShapeFormationAmoebots.Deterministic.meaning } := rfl

/-- The meanings of the assumptions of the variant `silbot_chirality` of `shape-formation-amoebots` are the ones the old
engine reads off its axes, with the variant's own goal (hub task 316); its model is the SILBOT engine's (hub task 145), so it
has no model equality. -/
theorem shape_formation_amoebots.parts_silbot_chirality_eq :
    MobilityMatters.Survey.ShapeFormationAmoebots.Models.parts_silbot_chirality = { partsOf MobilityMatters.Survey.ShapeFormationAmoebots.Models.axes_silbot_chirality MobilityMatters.Survey.ShapeFormationAmoebots.Models.familyGoal with goal := Assemble.Matter.Assumptions.Goal.ShapeFormationAmoebots.SilbotLine.meaning } := rfl

/-- The meanings of the assumptions of the variant `silbot_line` of `shape-formation-amoebots` are the ones the old
engine reads off its axes, with the variant's own goal (hub task 316); its model is the SILBOT engine's (hub task 145), so it
has no model equality. -/
theorem shape_formation_amoebots.parts_silbot_line_eq :
    MobilityMatters.Survey.ShapeFormationAmoebots.Models.parts_silbot_line = { partsOf MobilityMatters.Survey.ShapeFormationAmoebots.Models.axes_silbot_line MobilityMatters.Survey.ShapeFormationAmoebots.Models.familyGoal with goal := Assemble.Matter.Assumptions.Goal.ShapeFormationAmoebots.SilbotLine.meaning } := rfl

/-- The meanings of the assumptions of the variant `universal` of `shape-formation-amoebots` are the ones the old
engine reads off its axes. -/
theorem shape_formation_amoebots.parts_universal_eq :
    MobilityMatters.Survey.ShapeFormationAmoebots.Models.parts_universal = partsOf MobilityMatters.Survey.ShapeFormationAmoebots.Models.axes_universal MobilityMatters.Survey.ShapeFormationAmoebots.Models.familyGoal := rfl

/-- The composed model of the variant `universal` of `shape-formation-amoebots` is the old engine's. -/
theorem shape_formation_amoebots.model_universal_eq_assemble :
    MobilityMatters.Survey.ShapeFormationAmoebots.Models.model_universal =
      assembleT MobilityMatters.Survey.ShapeFormationAmoebots.Models.axes_universal MobilityMatters.Survey.ShapeFormationAmoebots.Models.familyGoal := by
  rw [assembleT_eq_amoebot _ _ (by decide) (by decide)]
  rfl

end MobilityMatters.Assemble.Matter.SplitCheck
