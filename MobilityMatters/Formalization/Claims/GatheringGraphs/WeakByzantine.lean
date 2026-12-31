module

public import MobilityMatters.Formalization.TeamFromInstance.Core
public import MobilityMatters.Formalization.Framework.FaultBudget

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `weak_byzantine` of the family `gathering-graphs`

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

section weak_byzantine
-- Variant "Weakly Byzantine agents".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, faults = weak-byzantine, ids = unique, timing = sync. -/
def assumptions_weak_byzantine : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("faults", "weak-byzantine"), ("ids", "unique"), ("timing", "sync")]

/-- **Survey result [Dieudonne2014Mischief]** (role "best"), on the variant "Weakly Byzantine agents", under the assumptions direction = undirected, dynamics = static, faults = weak-byzantine, ids = unique, timing = sync: f+2 agents, memory -, time \\text{poly}(n,\\log L).  Conditions the survey records for this result: $f$ known to all agents.  Introductory and current best (Theorem 3.10, unknown $n$); time polynomial in $n$ and in the length of the largest label of a good agent. With known $n$, any number of good agents gather within $4n^4\\cdot P(n,\\log L)$ rounds (Theorem 3.6; $P$ is the polynomial time bound of the rendezvous algorithm of Ta-Shma and Zwick [TaShma2014Deterministic]). -/
-- [Dieudonne2014Mischief] Thm 3.10 (p. 1:14, `n` unknown, `f + 2` good agents, time polynomial in
-- `n` and the length of the largest label of a good agent) and Thm 3.6 (p. 1:10, `n` known, any number
-- of good agents, time `4 n^4 P(n, length)`, `P` a polynomial), hub task 7067:
-- one algorithm for each budget `f >= 1` solves every admitted instance with at least the stated
-- number of good agents and at most `f` other agents, in every run in which dormant agents are woken by
-- the adversary or the first visitor.  `FU`: the size `n` unknown; `FK`: `n` known.  The row does not
-- read `M`.  Weaker than the source on one point (V1 of `FaultBudgetRows.lean`): the goal does not ask
-- that the common declaration is the first one; the strict versions are stated and proved there and in
-- `Survey/GatheringGraphs/FaultBudget/`.
-- `nU`, `lU`, `nK`, `lK`: the size and that length, bound at `_at_model`.
def obligation_Dieudonne2014Mischief_weak_byzantine_0 (M : Model) (hassumptions : M.assumptions = assumptions_weak_byzantine)
    (FU : FaultFamily) (FK : FaultFamily)
    (_hassumptionsU : ∀ f, (FU.model f).assumptions = assumptions_weak_byzantine)
    (_hassumptionsK : ∀ f, (FK.model f).assumptions = assumptions_weak_byzantine)
    (nU : ∀ f, (FU.model f).World → ℕ) (lU : ∀ f, (FU.model f).World → ℕ)
    (nK : ∀ f, (FK.model f).World → ℕ) (lK : ∀ f, (FK.model f).World → ℕ) : Prop :=
  (∃ c d : ℕ, ∀ f, 1 ≤ f → ClaimTOn (FU.model f) (FU.AtLeastClass f (f + 2)) .finite .finite .finite
      (.atMost fun w => c * (nU f w + lU f w + 1) ^ d)) ∧
    ∃ P : ℕ → ℕ → ℕ, (∃ c d, ∀ a b, P a b ≤ c * (a + b + 1) ^ d) ∧
      ∀ f, 1 ≤ f → ClaimTOn (FK.model f) (FK.AtLeastClass f 1) .finite .finite .finite
        (.atMost fun w => 4 * nK f w ^ 4 * P (nK f w) (lK f w))

/-- **Survey lower bound [Dieudonne2014Mischief]** on the measure `team`: at least f+2.  Bottleneck: indistinguishable Byzantine agents.   -/
-- [Dieudonne2014Mischief] Thm 3.11 (p. 1:16), hub task 7122: for every `f >= 1` no algorithm gathers every
-- admitted instance with exactly `f + 1` good and at most `f` weakly Byzantine agents, `n` unknown.
-- `stop f alg w`, bound at `_at_model`: in every run the good agents declare for the first time in one
-- common round and stop ([Dieudonne2014Mischief] p. 1:3).  Without it Thm 3.11 is false in the engine for
-- weakly Byzantine agents at `f = 1` (`FaultBudget.WeakLower.not_goodQuestionOn_FwU`): a program may
-- declare in every round.
-- The row does not read `M`.  One algorithm for each budget `f`, which it knows; dormant agents are woken by
-- the adversary or by the first visitor.
def obligation_lb_Dieudonne2014Mischief_weak_byzantine_0 (M : Model) (hassumptions : M.assumptions = assumptions_weak_byzantine)
    (F : FaultFamily) (_hassumptionsF : ∀ f, (F.model f).assumptions = assumptions_weak_byzantine)
    (stop : ∀ f, (F.model f).Algo → (F.model f).World → Prop) : Prop :=
  ∀ f, 1 ≤ f → ¬ ∃ alg : (F.model f).Algo,
      (∃ w, (F.model f).admits alg w ∧ F.ExactClass f (f + 1) w) ∧
        ∀ w, (F.model f).admits alg w → F.ExactClass f (f + 1) w →
          (F.model f).Solves alg w ∧ stop f alg w

/-- **Survey lower bound [Hirose2025SelfStabilizing]** on the measure `team`: at least \\text{impossible}.  Bottleneck: deciding when to stop.   -/
-- The precondition: no global knowledge: none of $n$, $k$, $f$ and the length of the largest label of a good agent is known (Theorem 3.1).
-- The precondition: holds for every number of good agents.
-- The precondition: since $f$ is unknown, a good agent may be the only one, so it must stop even if it meets no good agent; a single agent cannot visit every node of a ring of unknown size and stop (Lemma 3.1), and two good agents that each stop before visiting some node are placed in two graphs joined by an edge between those nodes, so they never meet.
-- The survey records this bound as *impossible*: no algorithm meets the
-- goal of the variant.  The preconditions above are part of the claim.
def obligation_lb_Hirose2025SelfStabilizing_weak_byzantine_1 (M : Model) (hassumptions : M.assumptions = assumptions_weak_byzantine) : Prop :=
  QuestionT M Bound.finite Bound.finite Bound.finite Bound.finite

/-- **Survey optimality**: the measure `team` of the variant "Weakly Byzantine agents" is tight.  $f+2$ for unknown $n$; $1$ for known $n$; both with $f$ known. With nothing known, no team gathers [Hirose2025SelfStabilizing]. -/
-- Hub tasks 7122, 7075, 7072.  `FU`, `n` unknown: `f + 1` good agents are too few ([Dieudonne2014Mischief]
-- Thm 3.11, p. 1:16) and `f + 2` are enough (Thm 3.10, p. 1:14).  `FK`, `n` known: one is enough (Thm 3.6,
-- p. 1:10); every instance has a good agent, so nothing is stated below that.  The sentence on
-- [Hirose2025SelfStabilizing] is `obligation_lb_Hirose2025SelfStabilizing_weak_byzantine_1`, not part of this row.
-- `stopU` and `stopK` are the property `stop` of the lower bound, on both sides of the tightness:
-- `stop f alg w`, bound at `_at_model`: in every run the good agents declare for the first time in one
-- common round and stop ([Dieudonne2014Mischief] p. 1:3).  Without it Thm 3.11 is false in the engine for
-- weakly Byzantine agents at `f = 1` (`FaultBudget.WeakLower.not_goodQuestionOn_FwU`): a program may
-- declare in every round.
-- The row does not read `M`.  One algorithm for each budget `f`, which it knows; dormant agents are woken by
-- the adversary or by the first visitor.
def obligation_optimal_team_weak_byzantine (M : Model) (hassumptions : M.assumptions = assumptions_weak_byzantine)
    (FU : FaultFamily) (_hassumptionsFU : ∀ f, (FU.model f).assumptions = assumptions_weak_byzantine)
    (stopU : ∀ f, (FU.model f).Algo → (FU.model f).World → Prop)
    (FK : FaultFamily) (_hassumptionsFK : ∀ f, (FK.model f).assumptions = assumptions_weak_byzantine)
    (stopK : ∀ f, (FK.model f).Algo → (FK.model f).World → Prop) : Prop :=
  ((∀ f, 1 ≤ f → ¬ ∃ alg : (FU.model f).Algo,
      (∃ w, (FU.model f).admits alg w ∧ FU.ExactClass f (f + 1) w) ∧
        ∀ w, (FU.model f).admits alg w → FU.ExactClass f (f + 1) w →
          (FU.model f).Solves alg w ∧ stopU f alg w) ∧
    (∀ f, 1 ≤ f → ∃ alg : (FU.model f).Algo,
      (∃ w, (FU.model f).admits alg w ∧ FU.AtLeastClass f (f + 2) w) ∧
        ∀ w, (FU.model f).admits alg w → FU.AtLeastClass f (f + 2) w →
          (FU.model f).Solves alg w ∧ stopU f alg w)) ∧
    (∀ f, 1 ≤ f → ∃ alg : (FK.model f).Algo,
      (∃ w, (FK.model f).admits alg w ∧ FK.AtLeastClass f (1) w) ∧
        ∀ w, (FK.model f).admits alg w → FK.AtLeastClass f (1) w →
          (FK.model f).Solves alg w ∧ stopK f alg w)

-- **Survey optimality**: the measure `time` of the variant "Weakly Byzantine agents" is unknown.  No lower bound on time beyond fault-free gathering is recorded.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Can weakly Byzantine agents solve self-stabilizing perpetual gathering (from arbitrary memory states, all good agents eventually always at one node) with no global knowledge? [Hirose2025SelfStabilizing] solve it with upper bounds on $n$, $k$ and $f$ and the length of the largest label of a good agent, and leave this open.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end weak_byzantine

end gathering_graphs

end Claims
