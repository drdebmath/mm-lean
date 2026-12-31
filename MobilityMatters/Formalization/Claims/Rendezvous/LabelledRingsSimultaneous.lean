module

public import MobilityMatters.Formalization.TeamFromInstance.Omega

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `labelled_rings_simultaneous` of the family `rendezvous`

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

section labelled_rings_simultaneous
-- Variant "Labelled agents in rings, simultaneous start".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, graph-size = finite, ids = unique, start = simultaneous, timing = sync, topology = ring. -/
def assumptions_labelled_rings_simultaneous : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("graph-size", "finite"), ("ids", "unique"), ("start", "simultaneous"), ("timing", "sync"), ("topology", "ring")]

/-- **Survey result [Dessmark2006Deterministic]** (role "best"), on the variant "Labelled agents in rings, simultaneous start", under the assumptions direction = undirected, dynamics = static, graph-size = finite, ids = unique, start = simultaneous, timing = sync, topology = ring: - agents, memory -, time O(d\\log \\lambda).  Conditions the survey records for this result: agents know that the graph is a ring, but not its size.  Introductory and current best (Lemmas 3.1, 3.2 and Theorem 3.1). -/
-- Read on the admitted instances (`ClaimT`, defect queue item 30): a `Claim` would
-- read the memory and time bounds on every world of the model.
def obligation_Dessmark2006Deterministic_labelled_rings_simultaneous_0 (M : Model) (hassumptions : M.assumptions = assumptions_labelled_rings_simultaneous) : Prop :=
  ClaimT M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.bigO (fun w => (M.startDistance w * (Nat.log2 (M.minLabel w) + 1))))

/-- **Survey lower bound [Dessmark2006Deterministic]** on the measure `time`: at least \\Omega(d\\log \\lambda).  Bottleneck: symmetry breaking.   -/
-- The precondition: rings, for every initial distance $d$ (Theorem 3.1).
-- The precondition: agents know that the graph is a ring.
-- The bound is in the labels or the initial distance: it is stated with the
-- growth clause (`NeedsOmegaTimeT M`), instances on which the bound itself grows.
def obligation_lb_Dessmark2006Deterministic_labelled_rings_simultaneous_0 (M : Model) (hassumptions : M.assumptions = assumptions_labelled_rings_simultaneous) : Prop :=
  NeedsOmegaTimeT M (fun w => (M.startDistance w * (Nat.log2 (M.minLabel w) + 1)))

-- **Survey optimality**: the measure `memory` of the variant "Labelled agents in rings, simultaneous start" is unknown.  Memory is unbounded.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

/-- **Survey optimality**: the measure `time` of the variant "Labelled agents in rings, simultaneous start" is tight.  $\\Theta(d\\log \\lambda)$. -/
-- The bound is in the labels or the initial distance: it is stated with the
-- growth clause (`ThetaBoundTimeT M`), instances on which the bound itself grows.
def obligation_optimal_time_labelled_rings_simultaneous (M : Model) (hassumptions : M.assumptions = assumptions_labelled_rings_simultaneous) : Prop :=
  ThetaBoundTimeT M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.bigO (fun w => (M.startDistance w * (Nat.log2 (M.minLabel w) + 1)))) (fun w => (M.startDistance w * (Nat.log2 (M.minLabel w) + 1)))

end labelled_rings_simultaneous

end rendezvous

end Claims
