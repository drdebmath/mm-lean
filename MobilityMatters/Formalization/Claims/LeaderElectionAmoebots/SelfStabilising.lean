module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `self_stabilising` of the family `leader-election-amoebots`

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

section self_stabilising
-- Variant "Stationary, fair scheduler, no orientation, no holes".

/-- The variant's assumptions, as the survey records them: memory = constant, movement = stationary, scheduler = strong, shape = simply-connected. -/
def assumptions_self_stabilising : Assumptions :=
  [("memory", "constant"), ("movement", "stationary"), ("scheduler", "strong"), ("shape", "simply-connected")]

-- **Survey result [Chalopin2025SelfStab]** (role "best"), on the variant "Stationary, fair scheduler, no orientation, no holes", under the assumptions memory = constant, movement = stationary, scheduler = strong, shape = simply-connected: - agents, memory -, time \\text{finite}.  Conditions the survey records for this result: Gouda-fair scheduler; self-stabilising: any initial memory.  Introductory and current best. The algorithm fails under an unfair scheduler (Section 6). Constant memory suffices although silent self-stabilising election in general networks needs $\\Omega(\\log n)$ bits, even on rings.
-- Not stated (hub task 274, coordinator ruling of 25 Nov 2026): false over the model by E1
-- (two-particle line, audit 274): the admitted simply connected two-particle start, with private
-- frames differing by a half-turn, gives equal occupancy views, and with no neighbour reads the fair
-- round-robin sequential run keeps both particles in equal states, so no program keeps one leader;
-- the falsity is the engine's (E1), not the paper's.  Also not faithful: [Chalopin2025SelfStab]
-- Theorem 2 (p. 13: "Starting from an arbitrary simply connected configuration any Gouda fair
-- execution ... eventually reaches a configuration in which no rules can be applied", with R1-R4
-- holding and a unique sink of the induced orientation; no quantitative bound) needs (i) arbitrary
-- initial registers (§2 pp. 6-7: "arbitrary initial contents"), while the engine starts every
-- particle at `p.init`; (ii) reads of the neighbours' registers with knowledge of the reverse port
-- labels (§2), absent by E1; (iii) Gouda fairness (§2 p. 7), while the engine admits every
-- per-particle fair sequential schedule, a larger set (§6 p. 22: the algorithm fails under an unfair
-- schedule); (iv) a silent unique-sink goal (silence, p. 7), while the model reads a leader flag in
-- each particle's own state and allows state changes forever (E6).  The paper's particles occupy one
-- node each (§2 p. 6); the engine admits expanded starts (E3).  Restate after the engine follow-up
-- (hub task 144: (ii), E3) and the per-variant goal readings of leader-election-amoebots (hub task
-- 1376, or its sibling planned task on self-stabilising starts and Gouda fairness: (i), (iii), (iv)).
-- Update (hub task #2984, 8 Dec 2026): (i)-(iv) and E3 are read by the opt-in source runtime
-- `MobilityMatters.Assemble.Matter.SelfStabRuntime` (arbitrary finite registers, one-hop reads with
-- reverse ports, persistent private frames, concurrent Gouda fairness with the Remark 1 transfer
-- `solvesConc_of_solvesSeq`, goal `VariantGoals.SelfStab.Goal`); its `Thm2Reading` is a one-hop
-- reading with `Bound.finite` strength (eventual success), STATED ONLY and not the paper's Theorem 2.
-- Still withheld: no binding of Algorithm 1 (p. 12) and of its triangle view (§2 pp. 9-10, Lemma 2)
-- to the runtime's one-hop inputs.

-- **Survey optimality**: the measure `moves` of the variant "Stationary, fair scheduler, no orientation, no holes" is tight.  No moves.
-- Not stated (hub task 274, coordinator ruling of 25 Nov 2026; retired, hub task 151 drops it): the
-- row was stated on the time slot (`Bound.exact 0` on the rounds; contract M1 of hub task 275), and
-- it is false over the model by E1 (two-particle line, audit 274: no program solves the admitted
-- simply connected two-particle start); a restatement on `M.onMoves` is equally false by E1.  The
-- record's "No moves" is [Chalopin2025SelfStab] §2 (p. 6: every particle is stationary) with
-- `movesTotal_eq_zero_of_stationary`.  Restate on `M.onMoves` after the engine follow-up (hub task
-- 144) and the per-variant goal readings (hub task 1376, or its sibling planned task).

-- **Survey optimality**: the measure `time` of the variant "Stationary, fair scheduler, no orientation, no holes" is unknown.  —
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end self_stabilising

end leader_election_amoebots

end Claims
