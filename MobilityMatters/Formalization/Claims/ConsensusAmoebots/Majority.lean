module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `majority` of the family `consensus-amoebots`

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

section majority
-- Variant "Majority consensus".

/-- The variant's assumptions, as the survey records them: goal = majority, lights = internal, memory = oblivious, orientation = chirality, scheduler = weak, shape = simply-connected. -/
def assumptions_majority : Assumptions :=
  [("goal", "majority"), ("lights", "internal"), ("memory", "oblivious"), ("orientation", "chirality"), ("scheduler", "weak"), ("shape", "simply-connected")]

/-- **Survey result [DiLuna2026Consensus]** (role "best"), on the variant "Majority consensus", under the assumptions goal = majority, lights = internal, memory = oblivious, orientation = chirality, scheduler = weak, shape = simply-connected: - agents, 23 colours, memory -, time O(n^2 d).  Conditions the survey records for this result: back-contraction; 2-hop view; a connected initial configuration of contracted particles without holes.  Introductory and current best (Theorem 16, algorithm QTMC); $d$ is the number of edges of a longest simple path of the initial configuration. A tie is decided by a third value. The correctness proofs (Lemmas 11 to 15) were read at the level of their statements. -/
-- Restated by review (coordinator, 27 Dec 2026): 23 colours and `O(n² d)` epochs ([DiLuna2026Consensus] Theorem 16,
-- p. 31), `d` the number of edges of a longest simple path of the start: `longest`, pinned at the model
-- (`ROW_BINDINGS`).  The bounds are asked on the admitted instances only.  The row asks for some
-- algorithm; it is not a statement about QTMC as printed, which fails (`Qtmc.qtmc_printed_fails`).
def obligation_DiLuna2026Consensus_majority_0 (M : Model) (hassumptions : M.assumptions = assumptions_majority) (longest : M.World → ℕ) : Prop :=
  ∃ C : ℕ, ∃ a : M.Algo, M.colours a ≤ 23 ∧ (∃ w, M.admits a w) ∧
      ∀ w, M.admits a w → M.Solves a w ∧ M.timeBounded a w ∧ M.time a w ≤ C * (M.size w ^ 2 * longest w)

-- **Survey optimality**: the measure `colours` of the variant "Majority consensus" is unknown.  23 colours; Claim 8 is stated for particles that do not see their own colour, and no lower bound is given for this setting.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Majority consensus" is unknown.  $O(n^2 d)$ epochs; the paper states no lower bound for majority consensus.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: The least number of colours for majority consensus with quiescent termination [DiLuna2026Consensus].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: A stabilizing algorithm for majority consensus [DiLuna2026Consensus].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: Majority consensus with a constant number of colours for particles that do not see their own colour, or without chirality [DiLuna2026Consensus].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end majority

end consensus_amoebots

end Claims
