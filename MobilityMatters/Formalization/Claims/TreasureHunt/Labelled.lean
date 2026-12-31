module

public import MobilityMatters.Formalization.TeamFromInstance.Omega
public import MobilityMatters.Formalization.Framework.NatQuantity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `labelled` of the family `treasure-hunt`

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

section labelled
-- Variant "Labelled nodes, locally finite graphs".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, graph-size = locally-finite, node-ids = labelled. -/
def assumptions_labelled : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("graph-size", "locally-finite"), ("node-ids", "labelled")]

/-- **Survey result [Bouchard2023Almost]** (role "best"), on the variant "Labelled nodes, locally finite graphs", under the assumptions direction = undirected, dynamics = static, graph-size = locally-finite, node-ids = labelled: - agents, memory -, time O(e(d)\\log d).  Conditions the survey records for this result: unbounded memory.  Introductory and current best; holds also in the fuel- and rope-restricted models, and refutes a 1999 conjecture of Awerbuch, Betke, Rivest and Singh. -/
-- [Bouchard2023Almost] Theorem 5.1, with unknown distance at most 1 < d ≤ r.
-- The binding fixes the class to 2 ≤ srcRadius w and takes d = max 2 dist(s,treasure).
-- Admitted graphs are connected. The bound counts rounds from wake-up, which bound
-- edge traversals for the single hunter. The model admits finite labelled graphs.
-- Read on model_labelled_firstHit (first hit at round r); retire with #1364.
def obligation_Bouchard2023Almost_labelled_0 (M : Model.WithNat "ballEdgesAtTreasureDistLog2")
    (hassumptions : M.assumptions = assumptions_labelled) (instances : M.World → Prop) : Prop :=
  ClaimOn M.toModel instances (Bound.exact 1) .finite .finite (Bound.bigO (fun w => M.q w))

/-- **Survey lower bound [Bouchard2023Almost]** on the measure `time`: at least \\Omega(e(d)).  Bottleneck: distance. -/
-- [Bouchard2023Almost] Proposition 2.1 (PDF p.6), approved #52 preview, step 2b.
-- Here d is the radius r from the source and the binding fixes q = e(r).
-- The model permits arbitrary fixed teams; the paper's lower bound is for one hunter.
-- Read on model_labelled_firstHit (first hit at round r); retire with #1364.
-- The precondition: $e(d)$: edges with an endpoint at distance below $d$.
-- The precondition: holds for every algorithm on some graphs.
def obligation_lb_Bouchard2023Almost_labelled_0 (M : Model.WithNat "ballEdgesBelowRadius")
    (hassumptions : M.assumptions = assumptions_labelled) : Prop :=
  NeedsOmegaTimeT M.toModel (fun w => M.q w)

-- **Survey optimality**: the measure `memory` of the variant "Labelled nodes, locally finite graphs" is tight.  No help is used.
-- Not stated (hub task 320): the survey records absence of help. Bound.exact 0 on M.bits
-- would constrain program memory (control states and register), which both sources permit.

-- **Survey optimality**: the measure `time` of the variant "Labelled nodes, locally finite graphs" is near.  A $\\log d$ factor.
-- The survey does not record this measure as tight (near), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Remove the $O(\\log d)$ factor between $O(e(d)\\log d)$ and $\\Omega(e(d))$ [Bouchard2023Almost].
-- Not stated (hub task 320). [Bouchard2023Almost] §7 asks whether the factor O(log d)
-- can be removed. The statement must express the source's traversal cost over its
-- locally finite graphs; the placeholder True did not express that question.

end labelled

end treasure_hunt

end Claims
