module

public import MobilityMatters.Survey.GatheringGraphs.FaultBudgetModels
public import MobilityMatters.Formalization.Claims.GatheringGraphs.WeakByzantine
public import MobilityMatters.Formalization.Claims.GatheringGraphs.Byzantine
public import MobilityMatters.Survey.GatheringGraphs.Models.Assumptions.WeakByzantine
public import MobilityMatters.Survey.GatheringGraphs.Models.Assumptions.Byzantine

@[expose] public section

/-!
# Statement preview: the team entries of `gathering-graphs/weak_byzantine` and
`gathering-graphs/byzantine` with a variable fault budget `f` (task #54, step 2a, 16 Nov 2026)

NOT GENERATED. The definitions `scripts/formalize.py` was to emit (step 2b, coordinator) into
`Formalization/Claims/GatheringGraphs/WeakByzantine.lean` and `.../Byzantine.lean`, namespace
`Claims.gathering_graphs`, for the entries approved in APPROVAL #54 (1/2, 2/2, 15 Nov 2026) and
the two FOLLOW-UPs #54 (16 Nov 2026, 14:35 and 16:51), now exist as generated rows (25 Dec 2026)
and are bound to the models in `Formalization/Bound/GatheringGraphs/{WeakByzantine,Byzantine}.lean`.
The generated rows for unknown `n` and the tight rows take a `stop` argument and ask for the common
FIRST declaration ([Dieudonne2014Mischief] p.1:3: the good agents declare and stop in the same
round); the known-size strongly Byzantine lower bound has no `stop`. The lower bounds and the tight
teams are proved in `Survey/GatheringGraphs/Rows/ByzantineTeam.lean`, the upper bounds in
`Rows/ByzantineBudget.lean`. This file keeps the earlier preview definitions in the namespace
`Previews.gathering_graphs` so that they do not clash with the generated names; the status of
each against the Lean theorems is in the table below.

**The shapes** (`Formalization/Framework/FaultBudget.lean`): an obligation is over a
`FaultFamily` `F` (a model per budget `f`, the number of good agents, the told size), with the
variant's assumptions for every `f`. `GoodQuestionOn F k`: for every `f ≥ 1`, no algorithm (one
per `f`: "The parameter f is known to all agents", [Dieudonne2014Mischief] p.1:3) gathers every
admitted instance with exactly `k f` good agents, at most `f` other agents (each may be
Byzantine) and the told size. `GoodClaimOn F k`: for every `f ≥ 1`, one algorithm gathers every
admitted instance with at least `k f` good agents, at most `f` other agents and the told size,
and covers one. `GoodQuestionOnFrom F f₀ k` is `GoodQuestionOn F k` for the budgets `f ≥ f₀`
(`goodQuestionOn_iff_from`: `GoodQuestionOn F k ↔ GoodQuestionOnFrom F 1 k`).

**The intended families** (`Survey/GatheringGraphs/FaultBudgetModels.lean`): `FwU` / `FwK`
(weakly Byzantine, unknown / known size) and `FsU` / `FsK` (strongly Byzantine); the theorems at
the end check that they meet the assumption hypotheses, and each obligation has an instance
`*_at_model` at its intended families, with `*_at_model_iff` (by `Iff.rfl`) unfolding it.

**The adversary and the remaining model gap** (documented in `FaultBudgetModels.lean`):

* *Walking Byzantine agents*: in these families a Byzantine agent stays on its node or moves to a
  neighbour in every round (`walkingWeakByzantine`, `walkingStrongByzantine`), as the papers'
  agent, which "can choose an arbitrary port when it moves" ([Dieudonne2014Mischief] p.1:3;
  [Bouchard2016Byzantine] p.2). Neither side is stated against a larger adversary than the papers'.
* *Dormant agents.* The papers' agents start dormant and are woken by an adversary or by the first
  agent that visits their node (p.1:3); the engine wakes every agent in round `0`. This gap is
  closed by the wake-up models `FwUW`, `FwKW`, `FsUW`, `FsKW` (`FaultBudgetWakeModels.lean`, hub
  task #107); the generated rows are bound at those families, except the known-size strongly
  Byzantine lower bound, which is bound at `FsK` (simultaneous start, no `stop`; `goodQuestionOnFrom_FsK`). The preview definitions below still
  use the simultaneous families `FwU`, `FwK`, `FsU`, `FsK` of `FaultBudgetModels.lean`. The
  impossibility sides transfer to the wake runs (`F*W_goodQuestionOn`, `F*W_goodQuestionOnFrom`).
* *The programs know `D`*, the port bound (the engine's convention). The impossibilities are not
  strengthened by it: the proof of Theorem 3.11 uses `G_{k,4}` and `G_{k,4t+2}`, both
  `(3k − 1)`-regular (p.1:16), and the proof of Theorem 4.7 uses one ring (p.1:25-26).

**Pages.** [Dieudonne2014Mischief]: TALG 11(1), article 1 (2014), printed pages `1:n` (= PDF page
`n`). [Bouchard2016Byzantine]: arXiv version, printed pages (PDF page = printed page + 1).

| entry | source | Lean | status |
|---|---|---|---|
| weak_byzantine, lower bound 0 (team `f + 2`, `n` unknown) | [Dieudonne2014Mischief] Thm 3.11, p.1:16 | `Previews.gathering_graphs.obligation_lb_Dieudonne2014Mischief_weak_byzantine_0_at_model` (`GoodQuestionOn FwU (f + 1)`) | REFUTED at `f = 1`: `FaultBudget/WeakLower.lean`, `not_goodQuestionOn_FwU` and `not_obligation_lb_Dieudonne2014Mischief_weak_byzantine_0_at_model`; the paper's theorem holds with the common first declaration (`strictQuestionOn_FwUW`), and the generated row over `FwUW` is PROVED in `Rows/ByzantineTeam.lean` |
| weak_byzantine, optimality team (tight) | Thm 3.11 p.1:16, Thm 3.10 p.1:14, Thm 3.6 p.1:10 | `Previews.gathering_graphs.obligation_optimal_team_weak_byzantine_at_model` | REFUTED at `f = 1`, through its lower half: `FaultBudget/WeakLower.lean`, `not_obligation_optimal_team_weak_byzantine_at_model`; the claim halves over `FwUW`, `FwKW` are PROVED (`dieudonne310_holds`, `dieudonne36_holds`, and the strict `dieudonne310_strict`, `dieudonne36_strict` in `FaultBudget/`), and the generated tight row (over `FwUW`, `FwKW`, with the common first declaration) is PROVED in `Rows/ByzantineTeam.lean` |
| byzantine, lower bound 0 (team `f + 1`, even `n` known; for `f ≥ 2`) | [Dieudonne2014Mischief] Thm 4.7, p.1:25 | `Previews.gathering_graphs.obligation_lb_Dieudonne2014Mischief_byzantine_0_at_model` (`GoodQuestionOnFrom FsK 2`) | PROVED over `FsK` for every `f ≥ 2`: `FaultBudget/StrongLower.lean`, `goodQuestionOnFrom_FsK`, `obligation_lb_Dieudonne2014Mischief_byzantine_0_at_model`; `f = 1` is excluded (false: a lone good agent that stops at once gathers, `Papers/GatheringModel.lean`, `haltAtOnce_gathers`) |
| byzantine, lower bound 1 (team `f + 2`, `n` unknown) | [Dieudonne2014Mischief] p.1:4 and Thm 3.11 | `Previews.gathering_graphs.obligation_lb_Dieudonne2014Mischief_byzantine_1_at_model` (`GoodQuestionOn FsU (f + 1)`) | NOT SETTLED without the stop; with the simultaneous first declaration it is PROVED (`FaultBudget/WeakLower.lean`, `strictQuestionOn_FsUW`; generated row over `FsUW`, `Rows/ByzantineTeam.lean`) |
| byzantine, optimality team (tight; known size for `f ≥ 2`) | Thms 4.7, 3.11 and [Bouchard2016Byzantine] Thms 3.3 (p.5), 4.3 (p.18) | `Previews.gathering_graphs.obligation_optimal_team_byzantine_at_model` | NOT SETTLED without the stop (its unknown-size lower half is `GoodQuestionOn FsU (f + 1)`; the known-size lower half is PROVED in `FaultBudget/StrongLower.lean` and the claim halves are PROVED over the wake families `FsKW`, `FsUW` as `bouchard33_holds`, `bouchard43_holds` in `FaultBudget/StrongKnown.lean`, `StrongUnknown.lean` (strict versions `bouchard33_strict`, `bouchard43_strict` included), and transferred to the simultaneous families `FsK`, `FsU` by `FsK_goodClaimOn_of_W`, `FsU_goodClaimOn_of_W` (`FaultBudgetWakeModels.lean`)); with the common first declaration over `FsUW`, `FsKW` the generated tight row is PROVED in `Rows/ByzantineTeam.lean` |
| weak_byzantine, optimality: "With nothing known, no team gathers [Hirose2025SelfStabilizing]" | another paper, `f` unknown | none here; generated row `obligation_lb_Hirose2025SelfStabilizing_weak_byzantine_1` | NOT STATED here (report-only, APPROVAL #54 2/2); the generated row over `model_weak_byzantine` is PROVED in `Survey/GatheringGraphs/HiroseImpossibility.lean` |

**Report-only clause.** The sentence of the weak_byzantine optimality note "With nothing known, no
team gathers [Hirose2025SelfStabilizing]" is a result of another paper, in a setting where `f` is
unknown; the families here have `f` known (one algorithm per `f`). It is already stated, over the
generated model, as `obligation_lb_Hirose2025SelfStabilizing_weak_byzantine_1` and proved in
`Survey/GatheringGraphs/HiroseImpossibility.lean`; it is not part of the optimality statement.

**The trivial lower side of the known-size weak entry** (`1` good agent): an instance has at least
one good agent (`1 ≤ goodCount`, the instance condition of the engine), so the class of `0` good
agents is empty and there is nothing to state; it is documented, not stated (APPROVAL #54 2/2).
-/

set_option linter.unusedVariables false

namespace Previews

open MobilityMatters.Formalization

namespace gathering_graphs

/-! ## The variant `weak_byzantine` -/

/-- **Survey lower bound [Dieudonne2014Mischief]** on the measure `team`: at least `f+2`.
Bottleneck: indistinguishable Byzantine agents. Preconditions: `n` unknown; Theorem 3.11: `f+1`
good agents cannot gather deterministically with termination in some networks.
Source: [Dieudonne2014Mischief] **Theorem 3.11, p.1:16**: "Let `f > 0` … Deterministic
`f`-Byzantine gathering of `f + 1` good agents is impossible in some network of the class `C_k`"
(weakly Byzantine agents, agents that do not know `n`, Section 3; `f` known to all agents,
p.1:3). The proof wakes every agent in the same round and fools agent `1` with `f` Byzantine
agents that mimic good ones; so the class is: exactly `f + 1` good agents and at most `f` other
agents, for every `f ≥ 1`. Its two graphs `G_{k,4}` and `G_{k,4t+2}` are both `(3k − 1)`-regular
(p.1:16), so the engine's knowledge of the port bound `D` gives the algorithm nothing the proof
denies it. The Byzantine agents walk along edges (`walkingWeakByzantine`), as in the paper. The measure counts the good agents (the paper's `k`), not the team.
Intended family: `FwU` (weakly Byzantine, unknown size).
Status: this statement (without the stop) is REFUTED at `f = 1` by `FaultBudget/WeakLower.lean`
(`not_goodQuestionOn_FwU`); the theorem holds with the simultaneous first declaration
(`strictQuestionOn_FwUW`). -/
def obligation_lb_Dieudonne2014Mischief_weak_byzantine_0 (F : FaultFamily)
    (hassumptions : ∀ f, (F.model f).assumptions =
      Claims.gathering_graphs.assumptions_weak_byzantine) : Prop :=
  GoodQuestionOn F (fun f => f + 1)

/-- **Survey optimality**: the measure `team` of the variant "Weakly Byzantine agents" is tight:
"`f+2` for unknown `n`; `1` for known `n`; both with `f` known."
Unknown size: the lower side is Theorem 3.11 of [Dieudonne2014Mischief] (p.1:16; see
`obligation_lb_Dieudonne2014Mischief_weak_byzantine_0`), the upper side **Theorem 3.10, p.1:14**:
"Assume that the number of good agents is at least `f + 2`. Algorithm Weak-Byz-Unknown-Size is a
correct algorithm for `f`-Byzantine gathering with weakly Byzantine agents" (`n` unknown).
Known size: the upper side is **Theorem 3.6, p.1:10**: "Algorithm Weak-Byz-Known-Size is a correct
algorithm for `f`-Byzantine gathering with weakly Byzantine agents and known size `n` of the
graph" (any number of good agents, so at least `1`); the lower side (at least one good agent) is
trivial and not stated: every instance has a good agent.
The Hirose2025 clause of the note is report-only (another paper, `f` unknown).
Status: this statement is REFUTED at `f = 1` by its lower half (`FaultBudget/WeakLower.lean`,
`not_obligation_optimal_team_weak_byzantine_at_model`). The claim halves are PROVED over the
wake-up families `FwUW`, `FwKW` (`dieudonne310_holds`, `dieudonne36_holds`), and the generated
tight row with the common first declaration is PROVED in `Rows/ByzantineTeam.lean`.
Intended families: `FU := FwU`, `FK := FwK`. -/
def obligation_optimal_team_weak_byzantine (FU FK : FaultFamily)
    (hassumptionsU : ∀ f, (FU.model f).assumptions =
      Claims.gathering_graphs.assumptions_weak_byzantine)
    (hassumptionsK : ∀ f, (FK.model f).assumptions =
      Claims.gathering_graphs.assumptions_weak_byzantine) : Prop :=
  (GoodQuestionOn FU (fun f => f + 1) ∧ GoodClaimOn FU (fun f => f + 2)) ∧
    GoodClaimOn FK (fun _ => 1)

/-! ## The variant `byzantine` -/

/-- **Survey lower bound [Dieudonne2014Mischief]** on the measure `team`: at least `f+1`.
Bottleneck: indistinguishable Byzantine agents. Preconditions: Theorem 4.7: `f` good agents cannot
gather deterministically against `f` strongly Byzantine agents; holds even in a ring of known size.
Source: [Dieudonne2014Mischief] **Theorem 4.7, p.1:25**: "When the faulty agents are strongly
Byzantine, then there is no deterministic algorithm for `f`-Byzantine gathering of `f` good agents,
even with a known size of the graph." The proof (p.1:26) runs two executions on an oriented ring
of `2f` nodes in which the `f` faulty agents use the labels `0, …, f − 1` of the good ones; the
engine lets a strongly Byzantine agent show any label from round `1` on, and no label is seen in
round `0` (dispersed start); the faulty agents walk along the ring (`walkingStrongByzantine`), as
in the paper. The proof uses one ring, so the port bound `D` is the same in both executions.
The class is: exactly `f` good agents, at most `f` other agents, the size told exactly, for every
**`f ≥ 2`** (`GoodQuestionOnFrom F 2`). At `f = 1` the statement is false and is excluded
(FOLLOW-UP #54 16:51): a lone good agent that never moves and stops in round `0` meets the stop
goal (`Papers/GatheringModel.lean`, `haltAtOnce_gathers`); the paper's "f good agents"
needs `f ≥ 2` there.
Status: PROVED over `FsK` for every `f ≥ 2` in `FaultBudget/StrongLower.lean`
(`goodQuestionOnFrom_FsK`, `obligation_lb_Dieudonne2014Mischief_byzantine_0_at_model`).
Intended family: `FsK` (strongly Byzantine, known size). -/
def obligation_lb_Dieudonne2014Mischief_byzantine_0 (F : FaultFamily)
    (hassumptions : ∀ f, (F.model f).assumptions =
      Claims.gathering_graphs.assumptions_byzantine) : Prop :=
  GoodQuestionOnFrom F 2 (fun f => f)

/-- **Survey lower bound [Dieudonne2014Mischief]** on the measure `team`: at least `f+2`.
Bottleneck: indistinguishable Byzantine agents. Preconditions: `n` unknown; inherited from weakly
Byzantine agents (Theorem 3.11).
Source: [Dieudonne2014Mischief] **p.1:4** (the lower bound `f + 2` for unknown `n` carries over
to strongly Byzantine agents) and **Theorem 3.11, p.1:16**: the Byzantine agents of its proof keep
their own labels, which a strongly Byzantine agent may do. The class is: exactly `f + 1` good
agents, at most `f` other agents, for every `f ≥ 1`.
Status: NOT SETTLED without the stop; with the simultaneous first declaration it is PROVED over
`FsUW` (`FaultBudget/WeakLower.lean`, `strictQuestionOn_FsUW`; generated row in
`Rows/ByzantineTeam.lean`).
Intended family: `FsU` (strongly Byzantine, unknown size). -/
def obligation_lb_Dieudonne2014Mischief_byzantine_1 (F : FaultFamily)
    (hassumptions : ∀ f, (F.model f).assumptions =
      Claims.gathering_graphs.assumptions_byzantine) : Prop :=
  GoodQuestionOn F (fun f => f + 1)

/-- **Survey optimality**: the measure `team` of the variant "Byzantine agents" is tight:
"`f+1` / `f+2`" (known / unknown size).
Known size: the lower side is Theorem 4.7 of [Dieudonne2014Mischief] (p.1:25; see
`obligation_lb_Dieudonne2014Mischief_byzantine_0`), stated for `f ≥ 2` only (it is false at
`f = 1`, where one good agent gathers), so "`f + 1`" is stated tight only for `f ≥ 2`; the upper
side [Bouchard2016Byzantine]
**Theorem 3.3, p.5**: "Deterministic `f`-Byzantine gathering of `k` good agents is possible in any
graph of known size if `k ≥ f + 1`."
Unknown size: the lower side is Theorem 3.11 of [Dieudonne2014Mischief] (see
`obligation_lb_Dieudonne2014Mischief_byzantine_1`), the upper side [Bouchard2016Byzantine]
**Theorem 4.3, p.18**: "Deterministic `f`-Byzantine gathering of `k` good agents is possible in
any graph of unknown size if `k ≥ f + 2`." In [Bouchard2016Byzantine] `f` is known to all agents
(p.2) and a Byzantine agent may forge labels (p.2).
Status: NOT SETTLED without the stop (the unknown-size lower half is `GoodQuestionOn FsU
(f + 1)`); the known-size lower half is PROVED in `FaultBudget/StrongLower.lean`, the claim halves
over the wake families `FsKW`, `FsUW` are PROVED as `bouchard33_holds`, `bouchard43_holds` in
`FaultBudget/StrongKnown.lean` and `FaultBudget/StrongUnknown.lean` (strict versions included),
and transferred to the simultaneous families `FsK`, `FsU` by `FsK_goodClaimOn_of_W`,
`FsU_goodClaimOn_of_W` (`FaultBudgetWakeModels.lean`); the generated tight row with the common
first declaration over `FsUW`, `FsKW` is PROVED in `Rows/ByzantineTeam.lean`.
Intended families: `FU := FsU`, `FK := FsK`. -/
def obligation_optimal_team_byzantine (FU FK : FaultFamily)
    (hassumptionsU : ∀ f, (FU.model f).assumptions =
      Claims.gathering_graphs.assumptions_byzantine)
    (hassumptionsK : ∀ f, (FK.model f).assumptions =
      Claims.gathering_graphs.assumptions_byzantine) : Prop :=
  (GoodQuestionOnFrom FK 2 (fun f => f) ∧ GoodClaimOn FK (fun f => f + 1)) ∧
    (GoodQuestionOn FU (fun f => f + 1) ∧ GoodClaimOn FU (fun f => f + 2))

/-! ## The intended families meet the assumption hypotheses -/

open MobilityMatters.Survey.GatheringGraphs.Models
open MobilityMatters.Survey.GatheringGraphs.FaultBudgetModels

theorem intended_FwU_assumptions :
    ∀ f, (FwU.model f).assumptions = Claims.gathering_graphs.assumptions_weak_byzantine :=
  fun f => (model_weakU_assumptions f).trans model_weak_byzantine_assumptions

theorem intended_FwK_assumptions :
    ∀ f, (FwK.model f).assumptions = Claims.gathering_graphs.assumptions_weak_byzantine :=
  fun f => (model_weakK_assumptions f).trans model_weak_byzantine_assumptions

theorem intended_FsU_assumptions :
    ∀ f, (FsU.model f).assumptions = Claims.gathering_graphs.assumptions_byzantine :=
  fun f => (model_strongU_assumptions f).trans model_byzantine_assumptions

theorem intended_FsK_assumptions :
    ∀ f, (FsK.model f).assumptions = Claims.gathering_graphs.assumptions_byzantine :=
  fun f => (model_strongK_assumptions f).trans model_byzantine_assumptions

/-! ## The obligations at their intended families (FOLLOW-UP #54 16:51, correction (3))

The hypotheses of an obligation fix only the assumptions of the family, not its good agents or its
told size; so each obligation is also stated at its intended families, where those are the
instance's good agents and the exact size (known) or nothing (unknown). -/

/-- E1 at its intended family `FwU`. REFUTED at `f = 1` by `FaultBudget/WeakLower.lean`,
`not_obligation_lb_Dieudonne2014Mischief_weak_byzantine_0_at_model`. -/
def obligation_lb_Dieudonne2014Mischief_weak_byzantine_0_at_model : Prop :=
  obligation_lb_Dieudonne2014Mischief_weak_byzantine_0 FwU intended_FwU_assumptions

theorem obligation_lb_Dieudonne2014Mischief_weak_byzantine_0_at_model_iff :
    obligation_lb_Dieudonne2014Mischief_weak_byzantine_0_at_model ↔
      GoodQuestionOn FwU (fun f => f + 1) :=
  Iff.rfl

/-- E2 at its intended families `FwU` (unknown size) and `FwK` (known size). REFUTED at `f = 1`
by `FaultBudget/WeakLower.lean`, `not_obligation_optimal_team_weak_byzantine_at_model`. -/
def obligation_optimal_team_weak_byzantine_at_model : Prop :=
  obligation_optimal_team_weak_byzantine FwU FwK intended_FwU_assumptions intended_FwK_assumptions

theorem obligation_optimal_team_weak_byzantine_at_model_iff :
    obligation_optimal_team_weak_byzantine_at_model ↔
      (GoodQuestionOn FwU (fun f => f + 1) ∧ GoodClaimOn FwU (fun f => f + 2)) ∧
        GoodClaimOn FwK (fun _ => 1) :=
  Iff.rfl

/-- E3 at its intended family `FsK`. PROVED for `f ≥ 2` in `FaultBudget/StrongLower.lean`
(`obligation_lb_Dieudonne2014Mischief_byzantine_0_at_model`). -/
def obligation_lb_Dieudonne2014Mischief_byzantine_0_at_model : Prop :=
  obligation_lb_Dieudonne2014Mischief_byzantine_0 FsK intended_FsK_assumptions

theorem obligation_lb_Dieudonne2014Mischief_byzantine_0_at_model_iff :
    obligation_lb_Dieudonne2014Mischief_byzantine_0_at_model ↔
      GoodQuestionOnFrom FsK 2 (fun f => f) :=
  Iff.rfl

/-- E4 at its intended family `FsU`. NOT SETTLED without the stop (with the simultaneous first
declaration it is PROVED, `strictQuestionOn_FsUW`). -/
def obligation_lb_Dieudonne2014Mischief_byzantine_1_at_model : Prop :=
  obligation_lb_Dieudonne2014Mischief_byzantine_1 FsU intended_FsU_assumptions

theorem obligation_lb_Dieudonne2014Mischief_byzantine_1_at_model_iff :
    obligation_lb_Dieudonne2014Mischief_byzantine_1_at_model ↔
      GoodQuestionOn FsU (fun f => f + 1) :=
  Iff.rfl

/-- E5 at its intended families `FsU` (unknown size) and `FsK` (known size), the simultaneous
start. NOT SETTLED without the stop (the unknown-size lower half is `GoodQuestionOn FsU (f + 1)`);
the known-size lower half is PROVED, and the claim halves over the wake families `FsUW`, `FsKW`
are PROVED as `bouchard43_holds`, `bouchard33_holds` and transferred to `FsU`, `FsK` by
`FsU_goodClaimOn_of_W`, `FsK_goodClaimOn_of_W`; the generated tight row with the common first
declaration over the wake families `FsUW`, `FsKW` is PROVED in `Rows/ByzantineTeam.lean`. -/
def obligation_optimal_team_byzantine_at_model : Prop :=
  obligation_optimal_team_byzantine FsU FsK intended_FsU_assumptions intended_FsK_assumptions

theorem obligation_optimal_team_byzantine_at_model_iff :
    obligation_optimal_team_byzantine_at_model ↔
      (GoodQuestionOnFrom FsK 2 (fun f => f) ∧ GoodClaimOn FsK (fun f => f + 1)) ∧
        (GoodQuestionOn FsU (fun f => f + 1) ∧ GoodClaimOn FsU (fun f => f + 2)) :=
  Iff.rfl

end gathering_graphs

end Previews
