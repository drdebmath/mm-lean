module

public import MobilityMatters.Formalization.Framework.NatQuantity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `advice` of the family `treasure-hunt`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/TreasureHunt.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace treasure_hunt
-- The survey's problem `treasure-hunt`: Treasure hunt
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section advice
-- Variant "Treasure hunt with advice".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, graph-size = finite, help = advice. -/
def assumptions_advice : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("graph-size", "finite"), ("help", "advice")]

/-- **Survey result [Miller2015Tradeoffs]** (role "best"), on the variant "Treasure hunt with advice", under the assumptions direction = undirected, dynamics = static, graph-size = finite, help = advice: - agents, memory O(d\\log(d\\cdot m/C)+\\log\\log m), time C.  Introductory and current best; on trees $O(d\\log(m/C)+\\log\\log m)$, nearly tight. -/
-- [Miller2015Tradeoffs] Theorem 3.1 (p.11): for integers 3 <= D <= C <= e, cost at most C
-- with O(D log(D e / C) + log log e) bits of advice on arbitrary graphs.  Hub task 834: one
-- hunter; the memory slot is the size of the advice (`bits` = the length of the oracle's
-- string); cost at most C is part of `Solves` (the budget C is in the instance), so the
-- time slot is `.finite`; q = D log2(D e / C) + log2 log2 e (`millerGraphBound`).  The
-- binding fixes the class to `MillerRange` (3 <= D <= C <= e) on `model_advice_graph`.
-- The tree bound of the note (Thm 4.1 p.14, O(D log(e / C) + log log e)) is
-- `millerTreeUpper` of `Survey/TreasureHunt/AdviceModel.lean`, over `model_advice_tree`.
-- Declared deviation: the model reads labelled nodes as the source does ("nodes have
-- distinct identities"); the survey's assumptions omit them (survey-data correction).
-- STATED ONLY.
def obligation_Miller2015Tradeoffs_advice_0 (M : Model.WithNat "millerAdviceGraph")
    (hassumptions : M.assumptions = assumptions_advice) (instances : M.World → Prop) : Prop :=
  ClaimOn M.toModel instances (Bound.exact 1) .finite (Bound.bigO (fun w => M.q w)) .finite

-- **Survey lower bound [Miller2015Tradeoffs]** on the measure `memory`: at least \\Omega(d\\log(m/C)).  Bottleneck: information.  
-- The precondition: to achieve cost $C$.
-- The precondition: $d$ = distance to the treasure, $m$ = number of edges.
-- The bound \\Omega(d\\log(m/C)) mentions quantities the model does not have (it knows only
-- the size, the number of edges, the number of agents and the degree of
-- the instance), so no proposition is stated for it; the survey's own
-- bound is in the text above.
-- Hub task 834: the bound is stated in the model file, not as a row over `M`:
-- `MobilityMatters.Survey.TreasureHunt.Models.millerTreeLower`
-- (`Survey/TreasureHunt/AdviceModel.lean`; [Miller2015Tradeoffs] Thms 3.2 p.12 and 4.2
-- p.15).  It quantifies the advised algorithm first and then a tree of a hard family with
-- Theta(e) edges and the treasure at distance D: a single fixed instance needs no advice,
-- since the oracle knows it.  STATED ONLY; not booked through `_at_model`.

-- **Survey optimality**: the measure `memory` of the variant "Treasure hunt with advice" is near.  A $\\log d$ inside the first term on arbitrary graphs.
-- The survey does not record this measure as tight (near), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Treasure hunt with advice" is tight.  Cost $C$ is the measure to minimise.
-- The survey does not record a value for this measure that the model can
-- state, so no proposition is stated for it; the survey's own words are in
-- the text above.

end advice

end treasure_hunt

end Claims
