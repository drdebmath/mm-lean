module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `ring_async_weak` of the family `gathering-oblivious-graphs`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/GatheringObliviousGraphs.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace gathering_oblivious_graphs
-- The survey's problem `gathering-oblivious-graphs`: Gathering by oblivious robots on graphs
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section ring_async_weak
-- Variant "Rings, ASYNC, weak multiplicity detection".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, faults = none, initial = dispersed, multiplicity = weak, network = ring, scheduler = async. -/
def assumptions_ring_async_weak : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("initial", "dispersed"), ("multiplicity", "weak"), ("network", "ring"), ("scheduler", "async")]

-- **Survey result [Klasing2008Ring]** (role "introductory"), on the variant "Rings, ASYNC, weak multiplicity detection", under the assumptions direction = undirected, dynamics = static, faults = none, initial = dispersed, multiplicity = weak, network = ring, scheduler = async: - agents, memory -, time \\text{finite}.  Conditions the survey records for this result: odd $k \\ge 3$; the start is not periodic.  Theorem 6.1; with Theorem 3.1 this settles odd $k$. Time is not analysed. For even $k$ the paper leaves open the symmetric starts whose axis passes through a node (Section 7).
-- Not stated (reviewed result, hub task 268, coordinator ruling of 23 Nov 2026): no model.
-- [Klasing2008Ring] Theorem 6.1 p.37: "Algorithm Odd-Gathering performs gathering of any
-- non-periodic configuration of an odd number of robots" (k ≥ 3, p.33; one robot per node at the
-- start, p.29; CORDA asynchronous Look-Compute-Move with instantaneous moves, p.38; global weak
-- multiplicity detection, p.28).  The family's engine has no asynchronous scheduler (engine
-- finding E1: `Scheduler` is fsync, ssync or sequential), so the variant has no model.  The
-- previous reading (one rule solves every admitted start of an odd team) drops the source's
-- class and is false in a faithful model: three robots on nodes 0, 2, 4 of the 6-ring form a
-- periodic start, which no algorithm gathers (Theorem 3.1 p.33).  A later statement needs the
-- class odd k ≥ 3, dispersed, not periodic as the parameter `instances` (follow-up: an async
-- ring engine with pending moves).

-- **Survey lower bound [Klasing2008Ring]** on the measure `time`: at least \\text{impossible}.  Bottleneck: symmetry breaking.  
-- Not stated (reviewed lower bound, hub task 268, coordinator ruling of 23 Nov 2026): no model.
-- [Klasing2008Ring] Theorem 3.1 p.33 ("Gathering is impossible for any periodic configuration")
-- and Theorem 3.2 p.33 ("Gathering is impossible for any edge-edge symmetric configuration";
-- n and k even), both by a synchronous adversary that keeps the symmetry.  The family's engine
-- has no asynchronous scheduler (engine finding E1), so the variant has no model; the previous
-- reading `QuestionT M finite finite finite finite` over an arbitrary model also lost the class.
-- A later statement is per start on the class: periodic, or edge-edge symmetric.

-- **Survey lower bound [Klasing2008Ring]** on the measure `time`: at least \\text{impossible}.  Bottleneck: symmetry breaking.  
-- Not stated (reviewed lower bound, hub task 268, coordinator ruling of 23 Nov 2026): no model.
-- [Klasing2008Ring] Proposition 2.1(1) p.33: "Gathering any 2 robots is impossible on any
-- ring"; the hard start is the adversary's (two robots at distance 1).  The family's engine has
-- no asynchronous scheduler (engine finding E1), so the variant has no model.  When an engine
-- exists the reading stays per ring size (team of two on every ring of `n ≥ 3` nodes, the start
-- chosen by the adversary).  Source note: the parity argument (the robots stay at odd distance
-- under the synchronous adversary) holds on even rings only; on odd rings the adversary must
-- activate one robot at a time (on the 3-ring the rule "move to the empty neighbour" gathers
-- both robots under the synchronous adversary).

-- **Survey lower bound [DEmidio2018Characterizing]** on the measure `time`: at least \\text{impossible}.  Bottleneck: asynchrony.  
-- The precondition: $k = 4$ robots on a ring of 7 nodes, from a symmetric start whose axis passes through a node (start (i) of their Fig. 3; Theorem 3.5).
-- The precondition: computer-assisted: Lemmas 3.2–3.4 restrict the moves any algorithm may make, and all 57 600 remaining strategies were explored and fail.
-- The precondition: the same robots gather in SSYNC (Theorem 4.2), so asynchrony is the obstacle.
-- The survey records this bound as *impossible*, under preconditions
-- the model cannot state (they restrict the claim to a sub-family or
-- a sub-case), so no proposition is stated for it; the survey's own
-- words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Rings, ASYNC, weak multiplicity detection" is unknown.  Time not analysed in [Klasing2008Ring]; later work on even $k$ was not read.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Even $k$: which symmetric starts whose axis passes through a node can be gathered? Left open by [Klasing2008Ring]; four robots on rings of seven and nine nodes cannot gather from some of them [DEmidio2018Characterizing], and the proofs do not extend to other ring sizes. Later ring papers listed in [Cicerone2025NonVertexTransitive] were not read here.
-- Not stated (hub task 268, coordinator ruling of 23 Nov 2026): no model.  The family's engine
-- has no asynchronous scheduler (engine finding E1).  The previous reading, `QuestionOnT M
-- (fun _ => True) (Bound.exact 4) finite finite finite` (no rule solves every admitted start of
-- four robots), is not the question but a known result: [Klasing2008Ring] Theorem 3.1 p.33 (the
-- periodic start 0, 2, 4, 6 on the 8-ring) and [DEmidio2018Characterizing] Theorem 3.5 p.65.
-- The question is [Klasing2008Ring] Section 7 p.38 ("symmetric non-periodic configurations of
-- an even number of robots with a node-on-axis type of symmetry") and
-- [DEmidio2018Characterizing] Section 8 p.73.

end ring_async_weak

end gathering_oblivious_graphs

end Claims
