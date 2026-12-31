module

public import MobilityMatters.Formalization.Framework.Omega

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `async` of the family `rendezvous`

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

section async
-- Variant "Asynchronous labelled agents".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, graph-size = finite, ids = unique. -/
def assumptions_async : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("graph-size", "finite"), ("ids", "unique")]

def assumptions_async_known_bound : Assumptions :=
  assumptions_async ++ [("knowledge", "bound-n")]

/-- [DeMarco2006Asynchronous] Thm 4.1 p.324 gives both agents a common size bound M.
The ring traversal-cost bound is NOT STATED (epochs and edge traversals differ). -/
def deMarcoAsyncKnownBound (M : Model)
    (hassumptions : M.assumptions = assumptions_async_known_bound) : Prop :=
  Claim M Bound.finite Bound.finite Bound.finite Bound.finite

/-- **Survey result [DeMarco2006Asynchronous]** (role "introductory"), on the variant "Asynchronous labelled agents", under the assumptions direction = undirected, dynamics = static, graph-size = finite, ids = unique: - agents, memory -, time \\text{finite}.  Conditions the survey records for this result: an upper bound on the size is known.  On a ring of known size, cost $O(n\\log \\lambda)$, which is optimal.

Legacy bounded-labels reading. The canonical row uses the known-bound model. -/
def obligation_DeMarco2006Asynchronous_async_0 (M : Model) (hassumptions : M.assumptions = assumptions_async) : Prop :=
  Claim M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.finite)

/-- **Survey result [Czyzowicz2012Everywhere]** (role "other"), on the variant "Asynchronous labelled agents", under the assumptions direction = undirected, dynamics = static, graph-size = finite, ids = unique: - agents, memory -, time \\text{finite}.  Feasible in every connected countable graph without any knowledge; cost at least exponential. -/
def obligation_Czyzowicz2012Everywhere_async_1 (M : Model) (hassumptions : M.assumptions = assumptions_async) : Prop :=
  Claim M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.finite)

/-- **Survey result [Dieudonne2015Polynomial]** (role "best"), on the variant "Asynchronous labelled agents", under the assumptions direction = undirected, dynamics = static, graph-size = finite, ids = unique: - agents, memory -, time \\text{poly}(n,\\log \\lambda).  First polynomial cost. -/
-- The bound(s) time \text{poly}(n,\log \lambda) could not be read off automatically, so this
-- obligation leaves that measure unconstrained; the survey's own bound is
-- in the text above.
-- In this variant the bounds in the labels and the initial distance are not
-- stated (reviewed table `RENDEZVOUS_LABEL_NOT_STATED`): the sources' measure is the **cost**, the total number of edge traversals of both agents, with meetings inside edges ([Dieudonne2015Polynomial] §1), while the primary asynchronous model measures time in activation epochs. Meetings inside an edge are read as swaps in one fair atomic round (D1).
def obligation_Dieudonne2015Polynomial_async_2 (M : Model) (hassumptions : M.assumptions = assumptions_async) : Prop :=
  Claim M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.finite)

/-- **Survey lower bound [Pattanayak2026Rendezvous]** on the measure `time`: at least \\Omega(n^4).  Bottleneck: exploration.  Preprint. -/
-- The precondition: Theorem 1.1(b) and Remark 3.7: adversary starts both agents simultaneously at equal speed (one edge per round) on the two-cover graph of Theorem 1.1 so they never meet inside an edge; at least $(1-o(1))n^4/1024$ edge traversals.
-- The precondition: holds even when $n$ and both labels are known.
-- Hub task 2493: the construction of Theorem 1.1(a), under Remark 3.7's alternating
-- adversary (p. 15), gives the stated epoch bound. Traversal cost is not stated
-- because this model measures time in epochs (#309).
def obligation_lb_Pattanayak2026Rendezvous_async_0 (M : Model) (hassumptions : M.assumptions = assumptions_async) : Prop :=
  NeedsOmegaTime M (fun w => (M.size w ^ 4))

-- **Survey optimality**: the measure `memory` of the variant "Asynchronous labelled agents" is unknown.  Memory is unbounded.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Asynchronous labelled agents" is gap.  $\\mathrm{poly}(n, \\log\\lambda)$ with a large exponent [Dieudonne2015Polynomial] versus $\\Omega(n^4)$ [Pattanayak2026Rendezvous] (preprint).
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Find an optimal-cost asynchronous rendezvous algorithm in arbitrary graphs (open problem of [Pelc2019Survey]).
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end async

end rendezvous

end Claims
