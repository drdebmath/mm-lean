module

public import MobilityMatters.Formalization.Framework.Core
public import MobilityMatters.Survey.Rendezvous.Goal

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `async_anonymous` of the family `rendezvous`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/Rendezvous.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace rendezvous
-- The survey's problem `rendezvous`: Rendezvous
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section async_anonymous
-- Variant "Asynchronous anonymous agents".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, graph-size = finite. -/
def assumptions_async_anonymous : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("graph-size", "finite")]

/-- **Survey result [Guilbault2011Asynchronous]** (role "best"), on the variant "Asynchronous anonymous agents", under the assumptions direction = undirected, dynamics = static, graph-size = finite: - agents, memory -, time \\text{finite}.  Introductory and current best. Feasible if and only if the views from the two starting nodes differ or the nodes are joined by a path whose sequence of ports reads the same in both directions (Theorem 1), in finite or countably infinite graphs; randomized agents meet with probability 1 from any starting nodes (Theorem 2). -/
-- [Guilbault2011Asynchronous] Thm 1 p.431, finite two-agent scope. Randomized Thm 2 is NOT STATED.
def obligation_Guilbault2011Asynchronous_async_anonymous_0 (M : Model) (hassumptions : M.assumptions = assumptions_async_anonymous) (world : M.World = MobilityMatters.Assemble.GraphAgents.GraphAgentInstance) : Prop :=
  let two (w : M.World) := (cast world w).team = 2
  let feasible (w : M.World) := MobilityMatters.Survey.Rendezvous.StartsFeasible (cast world w)
  ClaimOn M (fun w => two w ∧ feasible w) Bound.finite Bound.finite Bound.finite Bound.finite ∧
    ∀ a w, M.admits a w → two w → ¬ feasible w → ¬ M.Solves a w

-- **Survey optimality**: the measure `memory` of the variant "Asynchronous anonymous agents" is unknown.  Memory is unbounded.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Asynchronous anonymous agents" is unknown.  Cost not studied.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end async_anonymous

end rendezvous

end Claims
