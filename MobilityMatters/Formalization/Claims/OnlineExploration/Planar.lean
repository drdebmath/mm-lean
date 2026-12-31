module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `planar` of the family `online-exploration`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/OnlineExploration.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace online_exploration
-- The survey's problem `online-exploration`: Online exploration of weighted graphs
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section planar
-- Variant "Planar graphs".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, minors = planar, node-ids = labelled. -/
def assumptions_planar : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("minors", "planar"), ("node-ids", "labelled")]

-- **Survey result [Kalyanasundaram1994Constructing]** (role "best"), on the variant "Planar graphs", under the assumptions direction = undirected, dynamics = static, minors = planar, node-ids = labelled: - agents, memory -, time 16.  Introductory and current best, as reported by [Baligacs2026Exploration] and [Gehnen2025Graph]; not read. Corollary 13a of [Baligacs2026Exploration] with genus 0 recovers 16 for Blocking with parameter 2, through planar spanners of lightness $1+2/\\chi$.
-- Not stated (reviewed result, hub task 301, coordinator ruling of 19 Nov 2026, R1): no
-- online-exploration model: the ratio is a real cost over OPT and the row read Bound.exact 16;
-- [Kalyanasundaram1994Constructing] Thm 3.4 p.131 is an upper bound 16 ("The algorithm Shortcut
-- is 16-competitive"; competitive factor = supremum of tour length over optimal tour length,
-- p.126), while `Bound.exact 16` asks the time to be 16 on every instance (Framework/Core.lean:73),
-- which no correct algorithm meets (K2 has ratio 2).  Restated on the real ratio (RClaim,
-- planar weighted graphs, weights learned on visit, no triangle inequality, n unknown, p.125-126)
-- by planned task 152.

-- **Survey lower bound [Baligacs2026Lower]** on the measure `time`: at least 4.  Bottleneck: online graph revelation.  
-- Not stated (reviewed lower bound, hub task 301, coordinator ruling of 19 Nov 2026, R2):
-- NeedsTime constrains every instance and reads a step count (Framework/Omega.lean:66-68; a
-- one-node instance with time 0 refutes it); [Baligacs2026Lower] Thm 1 p.2 ("The competitive ratio
-- of the online graph exploration problem is at least 4, even when restricted to subcubic planar
-- graphs") is a supremum on the competitive ratio for deterministic algorithms (adaptive
-- adversary, pp.3-4).  Restated as RNeedsAt (deterministic algorithms, subcubic planar witness
-- class) by planned task 152.

-- **Survey optimality**: the measure `time` of the variant "Planar graphs" is tight.  Constants: between 4 and 16.
-- Not stated (reviewed optimality, hub task 301, coordinator ruling of 19 Nov 2026, R3): 4 against
-- 16 is a gap, not tightness (the survey's own note); its halves are the withdrawn R1 (upper 16,
-- [Kalyanasundaram1994Constructing] Thm 3.4 p.131) and R2 (lower 4, [Baligacs2026Lower] Thm 1 p.2).
-- The survey status "tight" goes to the coordinator's survey-data batch.

-- **Open question of the survey**: Close 4 against 16 on planar graphs.
-- Not stated (hub task 301, coordinator ruling of 19 Nov 2026, R4): the family has no model (no
-- planar weighted graph, no competitive ratio; planned task 152), so the least ratio rho of a
-- deterministic online algorithm, known to lie in [4, 16] ([Baligacs2026Lower] Thm 1 p.2;
-- [Kalyanasundaram1994Constructing] Thm 3.4 p.131), cannot be stated; it was the placeholder `True`.
-- The question is the survey's own; no source PDF poses it.

end planar

end online_exploration

end Claims
