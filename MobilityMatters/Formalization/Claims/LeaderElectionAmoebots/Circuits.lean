module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `circuits` of the family `leader-election-amoebots`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/LeaderElectionAmoebots.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace leader_election_amoebots
-- The survey's problem `leader-election-amoebots`: Leader election in programmable matter
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section circuits
-- Variant "Stationary, reconfigurable circuits, synchronous, randomized".

/-- The variant's assumptions, as the survey records them: algorithm = randomized, communication = circuits, memory = constant, movement = stationary, scheduler = synchronous. -/
def assumptions_circuits : Assumptions :=
  [("algorithm", "randomized"), ("communication", "circuits"), ("memory", "constant"), ("movement", "stationary"), ("scheduler", "synchronous")]

-- **Survey result [Feldmann2022Coordinating]** (role "best"), on the variant "Stationary, reconfigurable circuits, synchronous, randomized", under the assumptions algorithm = randomized, communication = circuits, memory = constant, movement = stationary, scheduler = synchronous: - agents, memory -, time O(\\log n).  Conditions the survey records for this result: with high probability; Monte Carlo: with small probability more than one candidate remains; one pin per edge suffices; no common chirality.  Introductory and current best (Theorem 1.1 and Section 1.2.1 of the arXiv version): all particles link their pins into one global circuit. In each step every candidate flips a coin and beeps on the circuit in the first of two rounds if it flipped heads, in the second if tails; if some candidate beeped in the first round, those that beeped in the second drop out. A second tournament run in parallel, repeated a constant number of times, ends the election after $\\Theta(\\log n)$ rounds. The scheme adapts the beeping-model election of Gilbert and Newport, as the authors report.
-- Not stated (hub task 272, coordinator rulings of 20 Nov 2026): no model.  The variant needs
-- reconfigurable circuits and synchronous rounds, which the assembler lacks
-- (Survey/LeaderElectionAmoebots/Models.lean: no axis `communication`, no value `synchronous` for
-- `scheduler`), and its results are randomised, with high probability (engine finding F3,
-- [Feldmann2022Coordinating] Thm 1.1 p. 4; [Warner2026Leader] §1 and Table 1, not a theorem).

-- **Survey result [Warner2026Leader]** (role "other"), on the variant "Stationary, reconfigurable circuits, synchronous, randomized", under the assumptions algorithm = randomized, communication = circuits, memory = constant, movement = stationary, scheduler = synchronous: - agents, memory -, time O(\\log n).  Conditions the survey records for this result: with high probability; Las Vegas: never two leaders; stated in Section 1 and Table 1, not as a theorem; the proofs are sketches.  Candidates are roots of trees that merge by coin flips, and a candidate stops only after checking, bit by bit, that no edge joins two trees, so the algorithm never elects two leaders. With noisy circuits, on which each particle hears a beep only with probability $1-\\varepsilon$ for a constant $\\varepsilon \\in (0,1)$ while communication between neighbours stays reliable, it takes $O(\\sqrt{\\log n}\\,\\log n)$ rounds with high probability (Theorem 1); once a leader exists, any stationary algorithm for noiseless circuits runs with a factor $O(\\sqrt{\\log n})$ of overhead (Theorem 2). It works on the triangular lattice and on the face-centred cubic lattice in three dimensions. A brief announcement.
-- Not stated (hub task 272, coordinator rulings of 20 Nov 2026): no model.  The variant needs
-- reconfigurable circuits and synchronous rounds, which the assembler lacks
-- (Survey/LeaderElectionAmoebots/Models.lean: no axis `communication`, no value `synchronous` for
-- `scheduler`), and its results are randomised, with high probability (engine finding F3,
-- [Feldmann2022Coordinating] Thm 1.1 p. 4; [Warner2026Leader] §1 and Table 1, not a theorem).

-- **Survey optimality**: the measure `moves` of the variant "Stationary, reconfigurable circuits, synchronous, randomized" is tight.  No moves.
-- Not stated (hub task 272, coordinator rulings of 20 Nov 2026): no model.  The variant needs
-- reconfigurable circuits and synchronous rounds, which the assembler lacks
-- (Survey/LeaderElectionAmoebots/Models.lean: no axis `communication`, no value `synchronous` for
-- `scheduler`), and its results are randomised, with high probability (engine finding F3,
-- [Feldmann2022Coordinating] Thm 1.1 p. 4; [Warner2026Leader] §1 and Table 1, not a theorem).

-- **Survey optimality**: the measure `time` of the variant "Stationary, reconfigurable circuits, synchronous, randomized" is unknown.  No lower bound for circuits in the papers read.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Give a lower bound on the rounds needed to elect a leader with circuits; neither paper read proves one.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end circuits

end leader_election_amoebots

end Claims
