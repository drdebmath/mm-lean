module

public import MobilityMatters.Formalization.Framework.Core
public import MobilityMatters.Formalization.Framework.FaultBudget
public import MobilityMatters.Assemble.GraphAgents.Advice

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `byzantine` of the family `gathering-graphs`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/GatheringGraphs.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace gathering_graphs
-- The survey's problem `gathering-graphs`: Gathering in graphs
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section byzantine
-- Variant "Byzantine agents".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, faults = strong-byzantine, ids = unique, timing = sync. -/
def assumptions_byzantine : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("faults", "strong-byzantine"), ("ids", "unique"), ("timing", "sync")]

/-- **Survey result [Dieudonne2014Mischief]** (role "introductory"), on the variant "Byzantine agents", under the assumptions direction = undirected, dynamics = static, faults = strong-byzantine, ids = unique, timing = sync: 2f+1 agents, memory -, time -.  Conditions the survey records for this result: $f$ known to all agents.  Introductory (Theorems 4.5 and 4.6): $2f+1$ good agents with known $n$, $4f+2$ with unknown $n$; deterministic but exponential time. For known $n$ and constant $f$ a randomized algorithm gathers $2f+1$ good agents in polynomial time with probability at least $1-1/n$ (Theorem 4.4). -/
-- [Dieudonne2014Mischief] Thm 4.5 (p. 1:24, `n` known, `2f + 1` good agents) and Thm 4.6 (p. 1:25,
-- `n` unknown, `4f + 2` good agents), hub task 7067:
-- one algorithm for each budget `f >= 1` solves every admitted instance with at least the stated
-- number of good agents and at most `f` other agents, in every run in which dormant agents are woken by
-- the adversary or the first visitor.  `FU`: the size `n` unknown; `FK`: `n` known.  The row does not
-- read `M`.  Weaker than the source on one point (V1 of `FaultBudgetRows.lean`): the goal does not ask
-- that the common declaration is the first one; the strict versions are stated and proved there and in
-- `Survey/GatheringGraphs/FaultBudget/`.
def obligation_Dieudonne2014Mischief_byzantine_0 (M : Model) (hassumptions : M.assumptions = assumptions_byzantine)
    (FU : FaultFamily) (FK : FaultFamily)
    (_hassumptionsU : ∀ f, (FU.model f).assumptions = assumptions_byzantine)
    (_hassumptionsK : ∀ f, (FK.model f).assumptions = assumptions_byzantine) : Prop :=
  GoodClaimOn FK (fun f => 2 * f + 1) ∧ GoodClaimOn FU (fun f => 4 * f + 2)

/-- **Survey result [Bouchard2016Byzantine]** (role "best"), on the variant "Byzantine agents", under the assumptions direction = undirected, dynamics = static, faults = strong-byzantine, ids = unique, timing = sync: f+1 agents, memory -, time -.  $f+2$ when $n$ is unknown; time exponential. -/
-- [Bouchard2016Byzantine] Thm 3.3 (p. 5, `n` known, `f + 1` good agents) and Thm 4.3 (p. 18, `n`
-- unknown, `f + 2` good agents), hub task 7067:
-- one algorithm for each budget `f >= 1` solves every admitted instance with at least the stated
-- number of good agents and at most `f` other agents, in every run in which dormant agents are woken by
-- the adversary or the first visitor.  `FU`: the size `n` unknown; `FK`: `n` known.  The row does not
-- read `M`.  Weaker than the source on one point (V1 of `FaultBudgetRows.lean`): the goal does not ask
-- that the common declaration is the first one; the strict versions are stated and proved there and in
-- `Survey/GatheringGraphs/FaultBudget/`.
def obligation_Bouchard2016Byzantine_byzantine_1 (M : Model) (hassumptions : M.assumptions = assumptions_byzantine)
    (FU : FaultFamily) (FK : FaultFamily)
    (_hassumptionsU : ∀ f, (FU.model f).assumptions = assumptions_byzantine)
    (_hassumptionsK : ∀ f, (FK.model f).assumptions = assumptions_byzantine) : Prop :=
  GoodClaimOn FK (fun f => f + 1) ∧ GoodClaimOn FU (fun f => f + 2)

/-- **Survey result [Bouchard2022Polynomial]** (role "other"), on the variant "Byzantine agents", under the assumptions direction = undirected, dynamics = static, faults = strong-byzantine, ids = unique, timing = sync: - agents, memory -, time \\text{poly}(n,\\log\\lambda).  Conditions the survey records for this result: good agents at least quadratic in $f$; $O(\\log\\log\\log n)$ bits of global knowledge.  First polynomial-time Byzantine gathering. $\\lambda$ is the smallest label of a good agent (the paper's $|l_{min}|$ is $\\log\\lambda$ here). -/
-- [Bouchard2022Polynomial] Thm 4.1 (p. 34), hub task 7124: one algorithm for all budgets `f`, which it does not
-- know, with the advice `ceil(log log N)` in binary, gathers every team with at least `5 f^2 + 6 f + 2` good and
-- at most `f` strongly Byzantine agents in every graph with at most `N` nodes, in time polynomial in `N` and
-- the length of the smallest label of a good agent.  `S.size` is the bound `N`, not the number of nodes.
-- `budget`, `good`, `minLen` are bound at `_at_model`.  The row does not read `M`: the starts may be shared and
-- the team may be larger than the graph (p. 2), which the variant's model does not admit.  Weaker than the
-- source: the goal does not ask that the common declaration is the first one (`bouchard41Strict` does).
def obligation_Bouchard2022Polynomial_byzantine_2 (M : Model) (hassumptions : M.assumptions = assumptions_byzantine)
    (S : Model) (_hassumptionsS : S.assumptions = assumptions_byzantine)
    (budget : S.World → ℕ) (good : S.World → ℕ) (minLen : S.World → ℕ) : Prop :=
  ∃ c d : ℕ, ∃ a : AdvisedAlgo S,
      (∀ w, a.oracle w = Nat.bits (Nat.clog 2 (Nat.clog 2 (S.size w)))) ∧
      (∃ w, S.admits (a.run w) w ∧ 5 * budget w ^ 2 + 6 * budget w + 2 ≤ good w ∧ S.team w ≤ good w + budget w) ∧
      ∀ w, S.admits (a.run w) w → 5 * budget w ^ 2 + 6 * budget w + 2 ≤ good w ∧ S.team w ≤ good w + budget w →
        S.Solves (a.run w) w ∧ S.timeBounded (a.run w) w ∧
          S.time (a.run w) w ≤ c * (S.size w + minLen w + 1) ^ d

/-- **Survey lower bound [Dieudonne2014Mischief]** on the measure `team`: at least f+1.  Bottleneck: indistinguishable Byzantine agents.   -/
-- [Dieudonne2014Mischief] Thm 4.7 (p. 1:25), hub task 7123: for every `f >= 2` no algorithm gathers every
-- admitted instance with exactly `f` good and at most `f` strongly Byzantine agents, `n` known.  At `f = 1`
-- it is false: one good agent stops at once.  Bound to the family in which all agents are awake from
-- round 0, which is the stronger statement (`FsKW_goodQuestionOnFrom`).  The row does not read `M`.
def obligation_lb_Dieudonne2014Mischief_byzantine_0 (M : Model) (hassumptions : M.assumptions = assumptions_byzantine)
    (F : FaultFamily) (_hassumptionsF : ∀ f, (F.model f).assumptions = assumptions_byzantine) : Prop :=
  GoodQuestionOnFrom F 2 (fun f => f)

/-- **Survey lower bound [Dieudonne2014Mischief]** on the measure `team`: at least f+2.  Bottleneck: indistinguishable Byzantine agents.   -/
-- [Dieudonne2014Mischief] p. 1:4 and Thm 3.11 (p. 1:16), hub task 7122: for every `f >= 1` no algorithm
-- gathers every admitted instance with exactly `f + 1` good and at most `f` strongly Byzantine agents,
-- `n` unknown.
-- `stop f alg w`, bound at `_at_model`: in every run the good agents declare for the first time in one
-- common round and stop ([Dieudonne2014Mischief] p. 1:3).  Without it Thm 3.11 is false in the engine for
-- weakly Byzantine agents at `f = 1` (`FaultBudget.WeakLower.not_goodQuestionOn_FwU`): a program may
-- declare in every round.
-- The row does not read `M`.  One algorithm for each budget `f`, which it knows; dormant agents are woken by
-- the adversary or by the first visitor.
def obligation_lb_Dieudonne2014Mischief_byzantine_1 (M : Model) (hassumptions : M.assumptions = assumptions_byzantine)
    (F : FaultFamily) (_hassumptionsF : ∀ f, (F.model f).assumptions = assumptions_byzantine)
    (stop : ∀ f, (F.model f).Algo → (F.model f).World → Prop) : Prop :=
  ∀ f, 1 ≤ f → ¬ ∃ alg : (F.model f).Algo,
      (∃ w, (F.model f).admits alg w ∧ F.ExactClass f (f + 1) w) ∧
        ∀ w, (F.model f).admits alg w → F.ExactClass f (f + 1) w →
          (F.model f).Solves alg w ∧ stop f alg w

/-- **Survey optimality**: the measure `team` of the variant "Byzantine agents" is tight.  $f+1$ / $f+2$. -/
-- Hub tasks 7122, 7123, 7073, 7074.  `FK`, `n` known: `f` good agents are too few for `f >= 2`
-- ([Dieudonne2014Mischief] Thm 4.7, p. 1:25; false at `f = 1`) and `f + 1` are enough ([Bouchard2016Byzantine]
-- Thm 3.3, p. 5).  `FU`, `n` unknown: `f + 1` are too few ([Dieudonne2014Mischief] p. 1:4 and Thm 3.11, p. 1:16)
-- and `f + 2` are enough ([Bouchard2016Byzantine] Thm 4.3, p. 18).
-- `stopU` and `stopK` are the property `stop` of the lower bound, on both sides of the tightness:
-- `stop f alg w`, bound at `_at_model`: in every run the good agents declare for the first time in one
-- common round and stop ([Dieudonne2014Mischief] p. 1:3).  Without it Thm 3.11 is false in the engine for
-- weakly Byzantine agents at `f = 1` (`FaultBudget.WeakLower.not_goodQuestionOn_FwU`): a program may
-- declare in every round.
-- The row does not read `M`.  One algorithm for each budget `f`, which it knows; dormant agents are woken by
-- the adversary or by the first visitor.
def obligation_optimal_team_byzantine (M : Model) (hassumptions : M.assumptions = assumptions_byzantine)
    (FU : FaultFamily) (_hassumptionsFU : ∀ f, (FU.model f).assumptions = assumptions_byzantine)
    (stopU : ∀ f, (FU.model f).Algo → (FU.model f).World → Prop)
    (FK : FaultFamily) (_hassumptionsFK : ∀ f, (FK.model f).assumptions = assumptions_byzantine)
    (stopK : ∀ f, (FK.model f).Algo → (FK.model f).World → Prop) : Prop :=
  ((∀ f, 2 ≤ f → ¬ ∃ alg : (FK.model f).Algo,
      (∃ w, (FK.model f).admits alg w ∧ FK.ExactClass f (f) w) ∧
        ∀ w, (FK.model f).admits alg w → FK.ExactClass f (f) w →
          (FK.model f).Solves alg w ∧ stopK f alg w) ∧
    (∀ f, 1 ≤ f → ∃ alg : (FK.model f).Algo,
      (∃ w, (FK.model f).admits alg w ∧ FK.AtLeastClass f (f + 1) w) ∧
        ∀ w, (FK.model f).admits alg w → FK.AtLeastClass f (f + 1) w →
          (FK.model f).Solves alg w ∧ stopK f alg w)) ∧
    ((∀ f, 1 ≤ f → ¬ ∃ alg : (FU.model f).Algo,
      (∃ w, (FU.model f).admits alg w ∧ FU.ExactClass f (f + 1) w) ∧
        ∀ w, (FU.model f).admits alg w → FU.ExactClass f (f + 1) w →
          (FU.model f).Solves alg w ∧ stopU f alg w) ∧
    (∀ f, 1 ≤ f → ∃ alg : (FU.model f).Algo,
      (∃ w, (FU.model f).admits alg w ∧ FU.AtLeastClass f (f + 2) w) ∧
        ∀ w, (FU.model f).admits alg w → FU.AtLeastClass f (f + 2) w →
          (FU.model f).Solves alg w ∧ stopU f alg w))

-- **Survey optimality**: the measure `time` of the variant "Byzantine agents" is unknown.  Polynomial only for large teams.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Polynomial-time Byzantine gathering with teams of size close to $f+1$.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end byzantine

end gathering_graphs

end Claims
