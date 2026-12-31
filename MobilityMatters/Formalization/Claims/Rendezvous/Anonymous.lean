module

public import MobilityMatters.Formalization.TeamFromInstance.Omega

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `anonymous` of the family `rendezvous`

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

section anonymous
-- Variant "Anonymous agents: memory".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, graph-size = finite, timing = sync. -/
def assumptions_anonymous : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("graph-size", "finite"), ("timing", "sync")]

/-- **Survey result [Czyzowicz2012Forget]** (role "best"), on the variant "Anonymous agents: memory", under the assumptions direction = undirected, dynamics = static, graph-size = finite, timing = sync: - agents, memory O(\\log n), time -.  Introductory and current best; any delay; also gives the first polynomial-time computation of a quotient graph. -/
-- Read on the admitted instances (`ClaimT`, defect queue item 30): a `Claim` would
-- read the memory and time bounds on every world of the model.
def obligation_Czyzowicz2012Forget_anonymous_0 (M : Model) (hassumptions : M.assumptions = assumptions_anonymous) : Prop :=
  ClaimT M (Bound.finite) (Bound.finite) (Bound.bigO (fun w => Nat.log2 (M.size w))) (Bound.finite)

/-- **Survey result [Pelc2019Time]** (role "best"), on the variant "Anonymous agents: memory", under the assumptions direction = undirected, dynamics = static, graph-size = finite, timing = sync: - agents, memory -, time (n+\\tau)^{O(n+\\tau)}.  Conditions the survey records for this result: every feasible start: nonsymmetric nodes with any delay, or symmetric nodes $u, v$ with delay $\\tau \\ge \\mathrm{Shrink}(u,v)$; no knowledge of $n$, $\\tau$ or the start nodes.  Introductory and current best for starts with a delay. Corollary 3.1: a start is feasible if and only if the nodes are nonsymmetric or $\\tau \\ge \\mathrm{Shrink}(u,v)$, the smallest distance at which the same sequence of ports leads from $u$ and from $v$ (Lemma 3.1 proves necessity); Algorithm UniversalRV meets for every feasible start (Theorem 3.1). The time bound is derived in Section 4. -/
-- The bound(s) time (n+\tau)^{O(n+\tau)} could not be read off automatically, so this
-- obligation leaves that measure unconstrained; the survey's own bound is
-- in the text above.
def obligation_Pelc2019Time_anonymous_1 (M : Model) (hassumptions : M.assumptions = assumptions_anonymous) : Prop :=
  Claim M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.finite)

/-- **Survey lower bound [Czyzowicz2012Forget]** on the measure `memory`: at least \\Omega(\\log n).  Bottleneck: symmetry breaking.   -/
-- The precondition: rings.
-- The precondition: holds even with simultaneous start.
def obligation_lb_Czyzowicz2012Forget_anonymous_0 (M : Model) (hassumptions : M.assumptions = assumptions_anonymous) : Prop :=
  NeedsOmega M (fun alg w => M.bits alg w) (fun w => Nat.log2 (M.size w))

-- **Survey lower bound [Pelc2019Time]** on the measure `time`: at least 2^{\\Omega(d)}.  Bottleneck: symmetry breaking.  
-- The precondition: symmetric start nodes at distance $d$ with a feasible delay, in a graph built from a regular tree whose ports give the agents no information (Theorem 4.1).
-- The precondition: for an algorithm that meets for every such start, as a universal algorithm must.
-- The bound 2^{\\Omega(d)} mentions quantities the model does not have (it knows only
-- the size, the number of edges, the number of agents and the degree of
-- the instance), so no proposition is stated for it; the survey's own
-- bound is in the text above.

/-- **Survey optimality**: the measure `memory` of the variant "Anonymous agents: memory" is tight.  $\\Theta(\\log n)$ bits. -/
-- Read on the admitted instances (`ThetaBoundT`, defect queue item 30): the old
-- shape read its claim on every world and grew the size, not the bound.
def obligation_optimal_memory_anonymous (M : Model) (hassumptions : M.assumptions = assumptions_anonymous) : Prop :=
  ThetaBoundT M (Bound.finite) (Bound.finite) (Bound.bigO (fun w => Nat.log2 (M.size w))) (Bound.finite) (fun alg w => M.bits alg w) (fun w => Nat.log2 (M.size w))

-- **Survey optimality**: the measure `time` of the variant "Anonymous agents: memory" is gap.  Exponential in $d$ (Theorem 4.1 of [Pelc2019Time]) against $(n+\\tau)^{O(n+\\tau)}$; whether a universal algorithm can run in time polynomial in $n$ and $\\tau$ is open.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Is there a universal algorithm that meets for every feasible start in time polynomial in $n$ and $\\tau$? Posed in [Pelc2019Time].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end anonymous

end rendezvous

end Claims
