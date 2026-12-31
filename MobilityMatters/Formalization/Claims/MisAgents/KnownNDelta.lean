module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `known_n_delta` of the family `mis-agents`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/MisAgents.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace mis_agents
-- The survey's problem `mis-agents`: Maximal independent set by agents
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section known_n_delta
-- Variant "Knowing $n$ and $\\Delta$".

/-- The variant's assumptions, as the survey records them: communication = local, direction = undirected, dynamics = static, ids = unique, knowledge = n-delta, timing = sync. -/
def assumptions_known_n_delta : Assumptions :=
  [("communication", "local"), ("direction", "undirected"), ("dynamics", "static"), ("ids", "unique"), ("knowledge", "n-delta"), ("timing", "sync")]

-- **Survey result [Pattanayak2024MIS]** (role "introductory"), on the variant "Knowing $n$ and $\\Delta$", under the assumptions communication = local, direction = undirected, dynamics = static, ids = unique, knowledge = n-delta, timing = sync: - agents, memory O(\\log n), time O(n\\Delta\\log n).  Theorems 3.4 and 3.5: $O(n\\Delta\\log n)$ rounds from dispersed and arbitrary starts. From a rooted start $O(n\\Delta)$ rounds with no knowledge (Theorem 3.1, listed under the rooted setting). Trees: $O(D^2)$ rounds from a rooted start with $O(\\log n)$ bits (Theorem 4.2); $O(D)$ rounds from a dispersed start knowing $\\Delta$, and $O(n)$ rounds from an arbitrary start knowing $n$ and $\\Delta$, both with $O(\\Delta+\\log n)$ bits (Theorems 4.3 and 4.4). Rectangular grids of $x \\times y$ nodes: $O(\\max(x, y))$ rounds with $O(\\log n)$ bits, knowing $x$ and $y$ (Theorem 5.1).
-- Not stated (reviewed result, hub task 281, coordinator ruling of 23 Nov 2026, R1): no model.
-- [Pattanayak2024MIS] Thm 3.5 (p.7): an MIS from an arbitrary configuration in O(n Delta log n)
-- rounds with O(log n) bits; Thm 3.4 (pp.6-7) from a dispersed one.  p.7: "Each agent has the
-- knowledge of n and Delta": the ID length l = c ceil(log n), the mega-phases of 2 l Delta rounds and
-- the phase switch at round 4 n Delta log n need both (Table 1 p.4).  The graph-agent engine gives
-- the program neither n (GA-known-n) nor Delta (only the instance's bound D >= Delta, engine finding
-- 1): `knowledge = n-delta` is UNIMPLEMENTED in `generate_models.py` and
-- `Knowledge/NDelta.lean` reads as none (#125 D5), so the variant has no model
-- (`Survey/MisAgents/Models.lean`), and a proposition over an arbitrary `M` with these
-- assumptions would be decided by a junk model.  Restated by planned hub task 141.

-- **Survey result [Kshemkalyani2026Leader]** (role "best"), on the variant "Knowing $n$ and $\\Delta$", under the assumptions communication = local, direction = undirected, dynamics = static, ids = unique, knowledge = n-delta, timing = sync: - agents, memory O(\\log n), time O(n\\log^2 n+D\\Delta\\log n).  Theorem 3: elect a leader (Theorem 1), then build the set from the dispersed configuration.
-- Not stated (reviewed result, hub task 281, coordinator ruling of 23 Nov 2026, R2): no model.
-- [Kshemkalyani2026Leader] Thm 3 (p.8): an MIS in O(n log^2 n + D Delta log n) rounds with
-- O(log n) bits per agent, D the diameter, after the leader election of Thm 1, which assumes
-- "prior knowledge of both the number of nodes n and the maximum degree" (sect. 1.1 p.2).
-- The graph-agent engine gives the program neither n nor Delta (GA-known-n; `knowledge = n-delta`
-- is UNIMPLEMENTED in `generate_models.py`), so the variant has no model.  A model would also have
-- to fix two engine readings: the rows read `M.degree`, the adversary's bound D >= Delta (engine
-- finding 1), and the algorithm writes into co-located agents (finding N1, constant factor).
-- Restated by planned hub task 141.

-- **Survey optimality**: the measure `memory` of the variant "Knowing $n$ and $\\Delta$" is unknown.  —
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Knowing $n$ and $\\Delta$" is unknown.  No lower bound recorded.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end known_n_delta

end mis_agents

end Claims
