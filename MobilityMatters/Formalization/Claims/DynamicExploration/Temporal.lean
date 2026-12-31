module

public import MobilityMatters.Formalization.TeamFromInstance.Core
public import MobilityMatters.Formalization.Framework.TemporalQuantities

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `temporal` of the family `dynamic-exploration`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/DynamicExploration.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace dynamic_exploration
-- The survey's problem `dynamic-exploration`: Exploration of dynamic graphs by teams
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section temporal
-- Variant "Temporally connected graphs, arbitrary topology".

/-- The variant's assumptions, as the survey records them: direction = undirected, timing = sync. -/
def assumptions_temporal : Assumptions :=
  [("direction", "undirected"), ("timing", "sync")]

/-- **Survey result [Gotoh2021Dynamic]** (role "best"), on the variant "Temporally connected graphs, arbitrary topology", under the assumptions direction = undirected, timing = sync: 2\\eta+1 agents, memory -, time -.  Introductory and current best; whiteboards of $O(\\log\\deg(v))$ bits at node $v$. -/
-- Source: [Gotoh2021Dynamic] (JCSS 122, 2021) Thm 5, p. 7: "Any G ∈ H can be explored by
-- 2η(G)+1 anonymous agents under the semi-synchronous scheduler" (Algorithm 1, p. 6, no
-- knowledge, perpetual exploration); Thm 6, p. 7: "possible iff k ≥ 2η+1".  Model §2.1-3.1,
-- pp. 3-5: temporally connected graphs, transient edges, H(η) = at most η transient edges.
-- Reading (hub task 101, restating the every-team form, which was false at k = 1, eta = 1):
-- one program, which does not read η, meets the goal on every admitted instance whose team
-- is at least 2·Q.evanescence w + 1; the class is inhabited.  Meant at
-- `TemporalBudget.temporalBudgetModel` with `Q := TemporalBudget.temporalQuantities`
-- (the instance budget `eta`, at least η(G) of every graph the instance admits); a free `Q`
-- is not credited.  NOT STATED: the per-graph 2η(G)+1 form, Ssync with eventual transport
-- (the model is synchronous), the O(log δ_v)-bit whiteboards (§2.3, p. 4; the model's are
-- unbounded), the time (survey: unknown), Thm 6 "only if".
def obligation_Gotoh2021Dynamic_temporal_0 (M : Model) (Q : TemporalQuantities M)
    (hassumptions : M.assumptions = assumptions_temporal) : Prop :=
  ClaimT M (Bound.atLeast (fun w => 2 * Q.evanescence w + 1)) (Bound.finite)
    (Bound.finite) (Bound.finite)

/-- **Survey lower bound [Gotoh2021Dynamic]** on the measure `agents`: at least 2\\eta+1.  Bottleneck: adversarial edge changes. -/
-- The precondition: $2\\eta$ agents fail even with identifiers, knowledge of $n$ and $k$, and unbounded whiteboards.
-- Source: [Gotoh2021Dynamic] Thm 3, p. 5: "There exist temporally connected time-varying
-- graphs G ∈ H(η) that cannot be explored by k = 2η agents", also with identifiers, a
-- network that is always connected, knowledge of n, m and k, and full synchrony.
-- Reading (hub tasks 63 and 842): for every η ≥ 1, no program meets the goal on every
-- admitted instance with exactly 2η agents and a budget of at most η transient edges.
-- The model's agents are anonymous, know nothing and are synchronous, which are special
-- cases of the theorem's.  Meant at `Q := TemporalBudget.temporalQuantities` (`ROW_BINDINGS`);
-- a free `Q` is not credited.  NOT STATED: fewer than 2η agents (Thm 6, p. 7, "only if").
def obligation_lb_Gotoh2021Dynamic_temporal_0 (M : Model) (Q : TemporalQuantities M)
    (hassumptions : M.assumptions = assumptions_temporal) : Prop :=
  ∀ eta : ℕ, 1 ≤ eta →
    QuestionOnT M (fun w => Q.evanescence w ≤ eta) (Bound.exact (2 * eta)) (Bound.finite)
      (Bound.finite) (Bound.finite)

/-- **Survey optimality**: the measure `agents` of the variant "Temporally connected graphs, arbitrary topology" is tight.  $2\\eta+1$. -/
-- Source: [Gotoh2021Dynamic] Thm 6, p. 7: "possible iff k ≥ 2η + 1".  The conjunction of the
-- lower row (Thm 3, p. 5) and the result row (Thm 5, p. 7) of this variant (hub tasks 63 and
-- 842), with their readings and what they leave out.
def obligation_optimal_agents_temporal (M : Model) (Q : TemporalQuantities M)
    (hassumptions : M.assumptions = assumptions_temporal) : Prop :=
  (∀ eta : ℕ, 1 ≤ eta →
      QuestionOnT M (fun w => Q.evanescence w ≤ eta) (Bound.exact (2 * eta)) (Bound.finite)
        (Bound.finite) (Bound.finite)) ∧
  ClaimT M (Bound.atLeast (fun w => 2 * Q.evanescence w + 1)) (Bound.finite)
    (Bound.finite) (Bound.finite)

-- **Survey optimality**: the measure `time` of the variant "Temporally connected graphs, arbitrary topology" is unknown.  —
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end temporal

end dynamic_exploration

end Claims
