module

public import MobilityMatters.Formalization.TeamFromInstance.Omega

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `anonymous_n_agents` of the family `collaborative-exploration`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/CollaborativeExploration.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace collaborative_exploration
-- The survey's problem `collaborative-exploration`: Collaborative exploration
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section anonymous_n_agents
-- Variant "Anonymous graphs with $k = n$ agents".

/-- The variant's assumptions, as the survey records them: communication = local, connectivity = free, direction = undirected, dynamics = static, team = k-eq-n, timing = sync. -/
def assumptions_anonymous_n_agents : Assumptions :=
  [("communication", "local"), ("connectivity", "free"), ("direction", "undirected"), ("dynamics", "static"), ("team", "k-eq-n"), ("timing", "sync")]

/-- **Survey result [Augustine2018Tradeoffs]** (role "introductory"), on the variant "Anonymous graphs with $k = n$ agents", under the assumptions communication = local, connectivity = free, direction = undirected, dynamics = static, team = k-eq-n, timing = sync: - agents, memory O(\\log n), time O(m).  Conditions the survey records for this result: knows $n$ and $m$.  Rooted dispersion; Augustine and Moses Jr. observe that any dispersion algorithm with $k=n$ solves $n$-agent exploration under the same conditions. -/
def obligation_Augustine2018Tradeoffs_anonymous_n_agents_0 (M : Model) (hassumptions : M.assumptions = assumptions_anonymous_n_agents) : Prop :=
  ClaimT M (Bound.atLeast (fun _ => 1)) (Bound.finite) (Bound.bigO (fun w => Nat.log2 (M.size w))) (Bound.bigO (fun w => M.edges w))

/-- **Survey result [Kshemkalyani2025Almost]** (role "best"), on the variant "Anonymous graphs with $k = n$ agents", under the assumptions communication = local, connectivity = free, direction = undirected, dynamics = static, team = k-eq-n, timing = sync: - agents, memory O(\\log n), time O(n).  Rooted dispersion in $O(k)$ rounds with $O(\\log(k+\\Delta))$ bits; exploration follows by the observation above (our inference, not stated in the paper). -/
def obligation_Kshemkalyani2025Almost_anonymous_n_agents_1 (M : Model) (hassumptions : M.assumptions = assumptions_anonymous_n_agents) : Prop :=
  ClaimT M (Bound.atLeast (fun _ => 1)) (Bound.finite) (Bound.bigO (fun w => Nat.log2 (M.size w))) (Bound.bigO (fun w => M.size w))

/-- **Survey lower bound [Kshemkalyani2019Efficient]** on the measure `time`: at least \\Omega(n).  Bottleneck: distance.   -/
-- The precondition: a path with all agents on one endpoint.
def obligation_lb_Kshemkalyani2019Efficient_anonymous_n_agents_0 (M : Model) (hassumptions : M.assumptions = assumptions_anonymous_n_agents) : Prop :=
  NeedsOmegaTimeT M (fun w => M.size w)

-- **Survey optimality**: the measure `memory` of the variant "Anonymous graphs with $k = n$ agents" is unknown.  Dispersion needs $\\Omega(\\log n)$ bits [Augustine2018Tradeoffs], but exploration need not disperse; no memory lower bound for exploration alone is recorded.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

/-- **Survey optimality**: the measure `time` of the variant "Anonymous graphs with $k = n$ agents" is tight.  $\\Theta(n)$ in the worst case over graphs. -/
def obligation_optimal_time_anonymous_n_agents (M : Model) (hassumptions : M.assumptions = assumptions_anonymous_n_agents) : Prop :=
  ThetaBoundTimeT M (Bound.atLeast (fun _ => 1)) (Bound.finite) (Bound.bigO (fun w => Nat.log2 (M.size w))) (Bound.bigO (fun w => M.size w)) (fun w => M.size w)

-- **Open question of the survey**: Can $n$ agents explore an anonymous tree in $o(n)$ rounds, e.g. $O(D^2)$, with local communication? With labelled nodes and global communication $D^2$ suffices [Disser2020General].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end anonymous_n_agents

end collaborative_exploration

end Claims
