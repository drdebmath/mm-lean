module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `trees` of the family `decontamination`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/Decontamination.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace decontamination
-- The survey's problem `decontamination`: Network decontamination
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section trees
-- Variant "Trees".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, knowledge = known, topology = tree. -/
def assumptions_trees : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("knowledge", "known"), ("topology", "tree")]

-- **Survey result [Barriere2002Capture]** (role "best"), on the variant "Trees", under the assumptions direction = undirected, dynamics = static, knowledge = known, topology = tree: \\text{optimal} agents, memory -, time -.  Introductory and current best; also a decentralised version with a linear number of messages.
-- Not stated (hub task 195, coordinator ruling of 19 Nov 2026): no model: knowledge=known (a map
-- of the tree with its port numbering) is not given to programs (engine finding GA-map, with
-- GA-known-n; defect queue item 38).  The previous obligation asked for every team, which is
-- stronger than the source and false: one agent leaves two leaves of K_{1,3} contaminated in
-- every round, from any start, even with jumps (#195 T3, star4_one_agent_not_treesGoal).
-- [Barriere2002Capture] Thm 1 (p.202) and Thm 2 (p.206): cs(T) searchers, all placed at one
-- homebase x0, and cs(T) = min_x cs_x(T) (sect. 4, p.204).  Restate with planned task 366 as
-- ClaimTOn, team >= mcsNumber w.H (home w), goal TreesGoal; #366 must prove mcsNumber T x <=
-- mu(x) (Barriere's edge cs_x, omega = 1; the node and edge numbers are not proved equal on
-- trees) or mark the row NOT FAITHFUL, and must run the plan under fair SSYNC (A1) with
-- co-located views only (E4).

-- **Survey optimality**: the measure `agents` of the variant "Trees" is tight.  Optimal team size.
-- The survey does not record an exact value for this measure, so no
-- proposition is stated for it; the survey's own words are in the text
-- above.

-- **Survey optimality**: the measure `time` of the variant "Trees" is unknown.  —
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end trees

end decontamination

end Claims
