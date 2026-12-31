module

public import MobilityMatters.Formalization.TeamFromInstance.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `defected_adversarial_one_axis` of the family `gathering`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/Gathering.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace gathering
-- The survey's problem `gathering`: Gathering
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section defected_adversarial_one_axis
-- Variant "Defected view over points, one common axis, ASYNC".
-- MODEL: hand-written and accepted (hub task 814, contract 853), bound by
-- `HAND_WRITTEN_BINDINGS`: `Survey/Gathering/DefectedAdversarialOneAxisModel.lean`.  The model
-- quantifies over every choice of K between 1 and n - 2, which may differ between the robots;
-- a robot's own position is not one of its K (deviation D8); delta = 1; frames are re-chosen at
-- every activation ([Shukla2026Gathering] Sect. 2, Theorem 6.1).

/-- The variant's assumptions, as the survey records them: body = point, faults = none, frames = one-axis, memory = oblivious, movement = non-rigid, multiplicity = none, opacity = transparent, scheduler = async, team = three-plus, view = points-defected, visibility = unlimited. -/
def assumptions_defected_adversarial_one_axis : Assumptions :=
  [("body", "point"), ("faults", "none"), ("frames", "one-axis"), ("memory", "oblivious"), ("movement", "non-rigid"), ("multiplicity", "none"), ("opacity", "transparent"), ("scheduler", "async"), ("team", "three-plus"), ("view", "points-defected"), ("visibility", "unlimited")]

/-- **Survey result [Shukla2026Gathering]** (role "best"), on the variant "Defected view over points, one common axis, ASYNC", under the assumptions body = point, faults = none, frames = one-axis, memory = oblivious, movement = non-rigid, multiplicity = none, opacity = transparent, scheduler = async, team = three-plus, view = points-defected, visibility = unlimited: - agents, 0 colours, memory -, time \\text{finite}.  Conditions the survey records for this result: $n \\ge 3$ and any $1 \\le K \\le n-2$, which may differ between robots; agreement on the direction and orientation of the $y$-axis; non-rigid moves of at least $\\delta$.  Introductory and current best (Theorem 6.1: \"In the adversarial (N, K) defected view model (N ≥ 3), Algorithm 2 solves gathering for asynchronous robots without multiplicity detection, provided they have agreement on the vertical axis of the local coordinate system\"). A robot that sees points north of it moves north, along one of two lines at $60^\\circ$ to the horizontal, toward the northernmost horizontal line it sees; a robot on that line waits while it sees robots below it, and otherwise an outermost robot moves to the apex of the equilateral triangle on the two outermost points of the line. The rule resembles that of [Bhagat2016Faulttolerant] for full views (setting *Crash faults, one common axis, opaque robots*). -/
def obligation_Shukla2026Gathering_defected_adversarial_one_axis_0 (M : Model) (hassumptions : M.assumptions = assumptions_defected_adversarial_one_axis) : Prop :=
  ClaimT M Bound.finite (Bound.atMost (fun _ => 0)) (Bound.finite) (Bound.finite)

/-- **Survey optimality**: the measure `colours` of the variant "Defected view over points, one common axis, ASYNC" is tight.  No colours. -/
def obligation_optimal_colours_defected_adversarial_one_axis (M : Model) (hassumptions : M.assumptions = assumptions_defected_adversarial_one_axis) : Prop :=
  ColourComplexityIsT M 0 Bound.finite

-- **Survey optimality**: the measure `time` of the variant "Defected view over points, one common axis, ASYNC" is unknown.  Finite time only; the paper reports simulations but proves no bound on epochs.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Can robots with defected views over points gather under ASYNC without agreement on an axis, for instance with chirality only? [Shukla2026Gathering] (Section 8) ask to relax the axis agreement; without any agreement, four robots that see two each cannot gather even under SSYNC in the distance-based view (setting *Distance-based defected view, SSYNC*).
-- Not stated (survey batch of 21 Nov 2026, hub task 629).  The question is about robots
-- without the common axis of this variant (chirality only), outside it.  The generator's
-- reading (at most 4 agents) took the four robots of the cited SSYNC impossibility for a bound.

end defected_adversarial_one_axis

end gathering

end Claims
