module

public import MobilityMatters.Formalization.Framework.Real
public import MobilityMatters.Formalization.Framework.RealQuantity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `estimates` of the family `online-exploration`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/OnlineExploration.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace online_exploration
-- The survey's problem `online-exploration`: Online exploration of weighted graphs
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section estimates
-- Variant "Known graph, weight estimates".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, knowledge = estimates, node-ids = labelled. -/
def assumptions_estimates : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("knowledge", "estimates"), ("node-ids", "labelled")]

/-- **Survey result [Gehnen2025Graph]** (role "best"), on the variant "Known graph, weight estimates", under the assumptions direction = undirected, dynamics = static, knowledge = estimates, node-ids = labelled: - agents, memory -, time \\vartheta.  Conditions the survey records for this result: unbounded computation: the walk solves a travelling-salesperson problem in advance.  Introductory and current best (Theorem 5): compute a shortest walk for the lower ends of the intervals and follow it, ignoring the revealed weights. -/
-- Restated by review (hub task 299, coordinator ruling of 23 Nov 2026, E1); STATED ONLY.
-- [Gehnen2025Graph] Theorem 5, PDF p.9: "An algorithm that precomputes the shortest possible
-- walk covering all vertices from start to end vertex, based on the lower bounds of the edges
-- and sticks to it, is at most alpha times worse than an optimal tour when alpha is the maximum
-- factor between the announced bounds of an edge".  Read on `model_estimates_vartheta`
-- (task #60): q = theta (the paper's alpha), cost = travelled weight / offline optimum.
-- `RClaimAt`: some algorithm explores every admitted instance with ratio at most theta(w).
-- The generated row left the time unconstrained (weaker than the source).
def obligation_Gehnen2025Graph_estimates_0 (M : Model.WithReal "estimateRatio")
    (hassumptions : M.assumptions = assumptions_estimates) : Prop :=
  RClaimAt M.toModel (Bound.finite) (Bound.finite) (Bound.finite) (fun _ => True)
      (fun w => M.q w)

/-- **Survey lower bound [Gehnen2025Graph]** on the measure `time`: at least \\min(\\vartheta, 2).  Bottleneck: online graph revelation. -/
-- Hub task 299 (ruling of 23 Nov 2026, E2): the approved preview of task #60
-- (`Formalization/Previews/OnlineExploration/Estimates.lean`, step 2b (a)); STATED ONLY.
-- [Gehnen2025Graph] Theorem 3, PDF p.7: "No algorithm for the GEEWE problem can achieve a
-- better competitive ratio then the maximum factor alpha between an upper and lower bound of
-- an announced edge weight when alpha <= 2"; Remark 4, PDF p.9: "if alpha >= 2, we still get a
-- lower bound of 2".  Supremum reading (`RNeedsAt`): for every algorithm that explores every
-- instance, every instance w0 with theta >= 1 and every eps > 0, some instance with the same
-- theta has ratio at least min(theta, 2) - eps.  Read on `model_estimates_vartheta`.
-- The precondition: a recursive instance of paths whose weights are announced in $[1, \\vartheta]$; the adversary reveals each weight when the agent arrives (Theorem 3 for $\\vartheta \\le 2$; Remark 4 gives 2 for $\\vartheta \\ge 2$).
def obligation_lb_Gehnen2025Graph_estimates_0 (M : Model.WithReal "estimateRatio")
    (hassumptions : M.assumptions = assumptions_estimates) : Prop :=
  RNeedsAt M.toModel M.q (fun w => (1 : ℝ) ≤ M.q w) (fun w => min (M.q w) 2)

-- **Survey optimality**: the measure `time` of the variant "Known graph, weight estimates" is gap.  Exactly $\\vartheta$ for $\\vartheta \\le 2$; for $\\vartheta > 2$, $\\vartheta$ against 2.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Does every graph admit a $\\tfrac{1+\\vartheta}{2}$-competitive algorithm when all weights are announced in the same interval $[1, \\vartheta]$ with $\\vartheta \\le 2$? Conjectured by [Gehnen2025Graph].
-- Not stated (hub task 299, coordinator ruling of 23 Nov 2026, E4): the conjecture is over the
-- class of every graph with one uniform announced interval [1, theta], theta <= 2, which no model
-- has (`model_estimates_vartheta`: any intervals; `model_estimates_complete_vartheta`: complete
-- graphs only); it was the placeholder `True`.  Source: [Gehnen2025Graph] sect. 4, p.15: "we
-- conjecture that there is an (1+alpha)/2-competitive algorithm for every graph structure and
-- alpha <= 2".

end estimates

end online_exploration

end Claims
