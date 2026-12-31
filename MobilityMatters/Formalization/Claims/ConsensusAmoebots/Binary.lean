module

public import MobilityMatters.Formalization.TeamFromInstance.Omega

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `binary` of the family `consensus-amoebots`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/ConsensusAmoebots.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace consensus_amoebots
-- The survey's problem `consensus-amoebots`: Consensus by particles
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section binary
-- Variant "Binary consensus".

/-- The variant's assumptions, as the survey records them: goal = binary, lights = external, memory = oblivious, scheduler = weak, shape = simply-connected. -/
def assumptions_binary : Assumptions :=
  [("goal", "binary"), ("lights", "external"), ("memory", "oblivious"), ("scheduler", "weak"), ("shape", "simply-connected")]

/-- **Survey result [DiLuna2026Consensus]** (role "best"), on the variant "Binary consensus", under the assumptions goal = binary, lights = external, memory = oblivious, scheduler = weak, shape = simply-connected: - agents, 4 colours, memory -, time \\Theta(n).  Conditions the survey records for this result: back-contraction; 2-hop view; $n \\ge 2$; a connected initial configuration of contracted particles without holes.  Introductory and current best (Theorem 10, algorithm QTBC): the decision $c_1$ is shown by $c_3$ and $c_0$ by $c_2$; the decision is $c_1$ whenever some particle starts with $c_1$, as in atomic commitment. -/
-- Read on the admitted instances (`ClaimT`, defect queue item 30): a `Claim` would
-- read the memory and time bounds on every world of the model.
def obligation_DiLuna2026Consensus_binary_0 (M : Model) (hassumptions : M.assumptions = assumptions_binary) : Prop :=
  ClaimT M (Bound.finite) (Bound.atMost (fun _ => 4)) (Bound.finite) (Bound.bigO (fun w => M.size w))

/-- **Survey lower bound [DiLuna2026Consensus]** on the measure `colours`: at least 4.  Bottleneck: decision needs colours.   -/
-- The precondition: Claim 8 and Corollary 9: three colours do not suffice for quiescent termination.
-- The precondition: particles do not see their own colour (FCOM).
-- The precondition: holds even with back-contraction.
-- The precondition: argued informally.
-- [DiLuna2026Consensus] Claim 8, p. 10: "It is impossible to solve the binary or majority
-- Consensus problems quiescently terminating if there are only three colors available, under
-- the FCOM model."  Read uniformly: no algorithm with at most three colours solves every
-- admitted instance (`QuestionT` = ¬`ClaimT`).  One instance alone may need fewer colours.
-- The source argues the claim informally, and the argument does not treat particles that end
-- in a disconnected configuration (`Survey/ConsensusAmoebots/BinaryColours.lean`).
-- Reviewed row (`REVIEWED_LOWER_BOUNDS` of `scripts/formalize.py`, hub task 6800).
def obligation_lb_DiLuna2026Consensus_binary_0 (M : Model) (hassumptions : M.assumptions = assumptions_binary) : Prop :=
  QuestionT M Bound.finite (Bound.atMost (fun _ => 3)) Bound.finite Bound.finite

/-- **Survey lower bound [DiLuna2026Consensus]** on the measure `time`: at least \\Omega(n).  Bottleneck: distance.   -/
-- The precondition: a line of $n$ particles with $c_1$ only at one end.
-- The precondition: the scheduler activates the particles in decreasing distance from that end.
-- The precondition: 2-hop view (proof of Theorem 10).
def obligation_lb_DiLuna2026Consensus_binary_1 (M : Model) (hassumptions : M.assumptions = assumptions_binary) : Prop :=
  NeedsOmegaTime M (fun w => M.size w)

-- **Survey optimality**: the measure `colours` of the variant "Binary consensus" is tight.  Exactly four (Claim 8, argued informally; Theorem 10).
-- The survey does not record an exact value for this measure, so no
-- proposition is stated for it; the survey's own words are in the text
-- above.

/-- **Survey optimality**: the measure `time` of the variant "Binary consensus" is tight.  $\\Theta(n)$ epochs. -/
-- Read on the admitted instances (`ThetaBoundTimeT`, defect queue item 30): the old
-- shape read its claim on every world and grew the size, not the bound.
def obligation_optimal_time_binary (M : Model) (hassumptions : M.assumptions = assumptions_binary) : Prop :=
  ThetaBoundTimeT M (Bound.finite) (Bound.atMost (fun _ => 4)) (Bound.finite) (Bound.bigO (fun w => M.size w)) (fun w => M.size w)

-- **Open question of the survey**: Can binary consensus with quiescent termination be solved without back-contraction, that is, under the commitment property of SILBOT? The paper adds back-contraction so that particles end contracted; the question is the atlas's.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end binary

end consensus_amoebots

end Claims
