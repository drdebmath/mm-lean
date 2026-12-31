module

public import MobilityMatters.Formalization.RingScopes
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Formalization.CollaborativeBounds
public import MobilityMatters.Formalization.Claims.AlignmentAmoebots
public import MobilityMatters.Formalization.Claims.BfsAgents
public import MobilityMatters.Formalization.Claims.BlackHoleSearchAmoebots
public import MobilityMatters.Formalization.Claims.BlackHoleSearch
public import MobilityMatters.Formalization.Claims.BridgingAmoebots
public import MobilityMatters.Formalization.Claims.BroadcastAgents
public import MobilityMatters.Formalization.Claims.CentralisedTransformations
public import MobilityMatters.Formalization.Claims.Chauffeuring
public import MobilityMatters.Formalization.Claims.CircleFormation
public import MobilityMatters.Formalization.Claims.CoatingAmoebots
public import MobilityMatters.Formalization.Claims.CollaborativeExploration
public import MobilityMatters.Formalization.Claims.CollisionFreeExploration
public import MobilityMatters.Formalization.Claims.CompressionAmoebots
public import MobilityMatters.Formalization.Claims.ConsensusAmoebots
public import MobilityMatters.Formalization.Claims.Convergence
public import MobilityMatters.Formalization.Claims.ConvexHullAmoebots
public import MobilityMatters.Formalization.Claims.DecidingAgents
public import MobilityMatters.Formalization.Claims.Decontamination
public import MobilityMatters.Formalization.Claims.Dispersion
public import MobilityMatters.Formalization.Claims.DynamicExploration
public import MobilityMatters.Formalization.Claims.EnergyDelivery
public import MobilityMatters.Formalization.Claims.EnergyDistributionAmoebots
public import MobilityMatters.Formalization.Claims.Evacuation
public import MobilityMatters.Formalization.Claims.ExplorationLuminous
public import MobilityMatters.Formalization.Claims.ExplorationRecolourable
public import MobilityMatters.Formalization.Claims.Exploration
public import MobilityMatters.Formalization.Claims.Flocking
public import MobilityMatters.Formalization.Claims.GatheringGraphs
public import MobilityMatters.Formalization.Claims.GatheringObliviousGraphs
public import MobilityMatters.Formalization.Claims.Gathering
public import MobilityMatters.Formalization.Claims.GrayHoleExploration
public import MobilityMatters.Formalization.Claims.HybridMaintenance
public import MobilityMatters.Formalization.Claims.HybridShapeFormation
public import MobilityMatters.Formalization.Claims.KGrouping
public import MobilityMatters.Formalization.Claims.LeaderElectionAgents
public import MobilityMatters.Formalization.Claims.LeaderElectionAmoebots
public import MobilityMatters.Formalization.Claims.LeaderElectionPlane
public import MobilityMatters.Formalization.Claims.LinearSearch
public import MobilityMatters.Formalization.Claims.MapConstruction
public import MobilityMatters.Formalization.Claims.MdsAgents
public import MobilityMatters.Formalization.Claims.MisAgents
public import MobilityMatters.Formalization.Claims.MovingTargetSearch
public import MobilityMatters.Formalization.Claims.MstAgents
public import MobilityMatters.Formalization.Claims.MutualVisibility
public import MobilityMatters.Formalization.Claims.NearGathering
public import MobilityMatters.Formalization.Claims.ObliviousExploration
public import MobilityMatters.Formalization.Claims.OnlineExploration
public import MobilityMatters.Formalization.Claims.PartitioningPlane
public import MobilityMatters.Formalization.Claims.Patrolling
public import MobilityMatters.Formalization.Claims.PatternFormation
public import MobilityMatters.Formalization.Claims.PatternSequences
public import MobilityMatters.Formalization.Claims.Rendezvous
public import MobilityMatters.Formalization.Claims.RingDeployment
public import MobilityMatters.Formalization.Claims.ScatteringAmoebots
public import MobilityMatters.Formalization.Claims.Scattering
public import MobilityMatters.Formalization.Claims.SeparationAmoebots
public import MobilityMatters.Formalization.Claims.Separation
public import MobilityMatters.Formalization.Claims.ShapeFormationAmoebots
public import MobilityMatters.Formalization.Claims.SubgraphCountingAgents
public import MobilityMatters.Formalization.Claims.SymmetricRendezvousSearch
public import MobilityMatters.Formalization.Claims.TreasureHunt
public import MobilityMatters.Formalization.Claims.UniformCircleFormation
public import MobilityMatters.Formalization.Claims.UniformDeploymentGraphs
public import MobilityMatters.Formalization.Claims.UniformDeploymentMyopic
public import MobilityMatters.Formalization.Claims.UniversalPatternFormation

@[expose] public section

/-!
# The obligations of the survey's claims

GENERATED FILE, by `scripts/formalize.py`.  For every problem of the survey and
every variant of it, the survey's results, lower bounds, optimality claims and open
questions as propositions over a model of the family (see
`MobilityMatters/Formalization/Framework.lean`).  Since 12 Nov 2026 they are one file
per family, `MobilityMatters/Formalization/Claims/<Family>.lean`, and this file only
imports them all; import a family's file to depend on that family only.

The obligations are `def`s, so that these files need no `sorry`: they say what is to
be proved.
-/
