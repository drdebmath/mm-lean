module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `pebbles` of the family `treasure-hunt`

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

section pebbles
-- Variant "Treasure hunt guided by pebbles".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, graph-size = finite, help = pebbles. -/
def assumptions_pebbles : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("graph-size", "finite"), ("help", "pebbles")]

/-- **Survey result [Gorain2022Pebble]** (role "best"), on the variant "Treasure hunt guided by pebbles", under the assumptions direction = undirected, dynamics = static, graph-size = finite, help = pebbles: - agents, memory O(d\\log\\Delta)\\ \\text{pebbles}, time O(d\\log\\Delta+\\log^3\\Delta).  Introductory and current best (SIROCCO 2021 bounds; whether the journal version improves them was not checked). -/
-- Restated by review (coordinator, 27 Dec 2026): `O(D log Δ)` pebbles and `O(D log Δ + log³ Δ)` edge traversals
-- ([Gorain2022Pebble] Theorem 2.1, p. 22).  `M.bits` is the number of pebbles, `M.degree` the maximum
-- degree `Δ`, and `log Δ` is `⌊log₂ Δ⌋ + 1`.  `dist` is the distance `D` from the start to the treasure,
-- pinned at the model (`ROW_BINDINGS`).  The bounds are asked on the admitted instances only.
def obligation_Gorain2022Pebble_pebbles_0 (M : Model) (hassumptions : M.assumptions = assumptions_pebbles) (dist : M.World → ℕ) : Prop :=
  ∃ c : ℕ, ∃ a : M.Algo, (∃ w, M.admits a w) ∧ ∀ w, M.admits a w → M.Solves a w ∧ M.timeBounded a w ∧
      M.time a w ≤ c * (dist w * (Nat.log2 (M.degree w) + 1) + (Nat.log2 (M.degree w) + 1) ^ 3) ∧
      M.bits a w ≤ c * (dist w * (Nat.log2 (M.degree w) + 1))

-- **Survey lower bound [Gorain2022Pebble]** on the measure `time`: at least \\Omega(d\\log\\Delta).  Bottleneck: port addressing.  
-- The precondition: any number of pebbles.
-- The precondition: $d$ = distance to the treasure.
-- The bound \\Omega(d\\log\\Delta) mentions quantities the model does not have (it knows only
-- the size, the number of edges, the number of agents and the degree of
-- the instance), so no proposition is stated for it; the survey's own
-- bound is in the text above.

-- **Survey optimality**: the measure `memory` of the variant "Treasure hunt guided by pebbles" is unknown.  No lower bound on the number of pebbles recorded.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Treasure hunt guided by pebbles" is near.  An additive $\\log^3\\Delta$.
-- The survey does not record this measure as tight (near), so there is no
-- proposition to state; the survey's own words are in the text above.

end pebbles

end treasure_hunt

end Claims
