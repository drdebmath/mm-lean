module

public import MobilityMatters.Assemble.ObliviousGraphGatheringTeam
public import MobilityMatters.Assemble.ObliviousCompleteGathering
public import MobilityMatters.Assemble.ObliviousGraphGatheringNVT
public import MobilityMatters.Assemble.ObliviousGridGathering
public import MobilityMatters.Assemble.ObliviousHypercubeGathering
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common

@[expose] public section

/-!
# The model of the variant `complete_rr` of the family `gathering-oblivious-graphs`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering

/-- **The placements of one occupancy, [Cicerone2025Gathering] §3 p.4 and Theorem 2 p.6** (hub
task 266): for the index `⟨n, S⟩`, the instances on `K_n` whose occupied nodes are exactly `S`,
with at least two occupied nodes; the team and the towers are free ("If there exists a gathering
algorithm for all the placements of robots corresponding to C, we say that C is gatherable",
§3 p.4).  Inhabited: `⟨3, {0, 1}⟩` holds `Complete.w3`. -/
def occClass_complete_rr (i : Σ n : ℕ, Finset (Fin n)) (w : CInstance) : Prop :=
  2 ≤ i.2.card ∧ ∃ h : w.n = i.1, Finset.univ.image (fun j => Fin.cast h (w.start j)) = i.2

/-- The **axes** of the variant "Complete graphs, round robin" of the family
`gathering-oblivious-graphs`, as the survey records them:
`direction = undirected`, `dynamics = static`, `faults = none`,
`initial = arbitrary`, `multiplicity = none`, `network = complete`,
`order = round-robin`, `scheduler = sequential`. The axes the variant does not
record are the defaults of the family. The **fault budget** of the variant is
`f = 0`: the number of agents that may misbehave is a parameter of the variant
and not of the instance. -/
def axes_complete_rr : GatherAxes where
  direction := .undirected
  dynamics := .static
  faults := .none
  initial := .arbitrary
  multiplicity := .none
  network := .complete
  order := .roundRobin
  scheduler := .sequential

/-- The **model** of the variant "Complete graphs, round robin" of the family
`gathering-oblivious-graphs`: from some round on, every robot stands on one
node, for good ([Klasing2008Ring], [Navarra2025Oblivious]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Cicerone2025Gathering] and their Lean reading** (hub
task 266, ruling of 20 Nov 2026): §2 pp.2-3, §3 pp.4-6.

Graph: the complete graph `K_n`, `n ≥ 3` (`CInstance`; `K_2` is not
formalised, engine finding E5). Robots: `k ≥ 2`, anonymous, oblivious and
disoriented, possibly sharing nodes (§2 p.2): `initial := .arbitrary`; the
engine also admits `k = 1` (E5). View: no multiplicity detection (§2 p.3):
`multiplicity := .none`, each node shows `0` or `1`, through a frame the
adversary chooses and which fixes the robot's node (E4).

Scheduler: round robin (§2 p.3: the robots are "activated one at a time" and
"again activated in the same order"; an epoch is `k` rounds):
`scheduler := .sequential`, `order := .roundRobin`, one cyclic order chosen by
the adversary (E3). Goal: `Gathers` (p.4,
`Survey/GatheringObliviousGraphs/Goal.lean` ).

Gatherability (§3 p.4): a configuration is the 0/1 occupancy, and the team and
the towers are the adversary's (engine finding E6). An instance fixes the team
and the placement, so the impossibility rows quantify over the instances of
one occupancy, `occClass_complete_rr` (index: the size `n` and the occupied
set `S`, `|S| ≥ 2` ); the single-placement reading is false (`K_3`, two robots
on two nodes). -/
noncomputable def model_complete_rr : Model :=
  assembleCompleteT axes_complete_rr familyGoal

/-- The team belongs to the instance. -/
theorem model_complete_rr_teamAt (u : model_complete_rr.Algo) (w : model_complete_rr.World) :
    model_complete_rr.teamAt u w = model_complete_rr.team w := by
  rfl

end MobilityMatters.Survey.GatheringObliviousGraphs.Models
