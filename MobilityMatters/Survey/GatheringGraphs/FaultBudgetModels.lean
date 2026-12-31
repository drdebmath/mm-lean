module

public import MobilityMatters.Formalization.Framework.FaultBudget
public import MobilityMatters.Assemble.GraphAgents.ComposeFacts
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Local
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.BoundN
public import MobilityMatters.Survey.GatheringGraphs.Models.WeakByzantine
public import MobilityMatters.Survey.GatheringGraphs.Models.Byzantine
public import MobilityMatters.Techniques.GraphInstances.RingInstance

@[expose] public section

/-!
# The Byzantine-gathering models with a variable fault budget `f` (task #54, 16 Nov 2026)

NOT GENERATED. Hand-written, additive models (APPROVAL #54, D2, as amended by the two FOLLOW-UPs
#54 of 16 Nov 2026): no generated model file and no `Model` field changes. Four families of models of the
family `gathering-graphs`, indexed by the fault budget `f`, for the `FaultFamily` shapes of
`Formalization/Framework/FaultBudget.lean`:

| family | faults | size of the graph | model `f ↦ …` |
|---|---|---|---|
| `FwU` | weakly Byzantine | unknown | `model_weakU f` |
| `FwK` | weakly Byzantine | known (told exactly) | `model_weakK f` |
| `FsU` | strongly Byzantine | unknown | `model_strongU f` |
| `FsK` | strongly Byzantine | known (told exactly) | `model_strongK f` |

**The axes.** Each member is the generated variant's axes (`axes_weak_byzantine`,
`axes_byzantine`) with these changes and nothing else:

* `crashes := f`: the budget of Byzantine agents (the generated variants fix `f = 1`);
* `communication := .local` (FOLLOW-UP #54, (a)): co-located agents see each other's labels and
  exchange what they know, as in the papers ([Dieudonne2014Mischief] p.1:3: "When several agents
  are at the same node in the same round, they see the labels of the other agents and can exchange
  all information they currently have"; [Bouchard2016Byzantine] p.2 of the paper, PDF p.3, the
  same). The generated variants had `communication := .none`, which made every program silent;
  hub task #100 corrected them (`GRAPH_SOURCE_AXES` of `scripts/generate_models.py`), so the
  generated variants now have `communication := .local` too and this change is redundant (kept, as
  it documents the papers' reading);
* for the known-size families, `knowledge := .boundN` with the meaning `Knowledge.BoundN`: the
  team builder's `withBoundFixed` branch (`composeT`), where an algorithm is a family `N ↦ A_N` and
  an instance is a pair `(w, N)` with `size w ≤ N`. The family's `toldSize` keeps `N = n` exactly
  (APPROVAL #54, D2: the paper's agents "know the number n of nodes", p.1:3; the polynomial-bound
  extension is not used).

**The walking adversary** (FOLLOW-UP #54 of 16 Nov 2026, 16:51, correction (1)). The parts are the
generated parts with local communication and one more change, the faults meaning: the engine's
`Faults.WeakByzantine.meaning` / `Faults.StrongByzantine.meaning` constrain only the agents outside
`F`, so a Byzantine agent could jump to any node in a round. The papers' Byzantine agent walks:
it "can choose an arbitrary port when it moves" ([Dieudonne2014Mischief] p.1:3;
[Bouchard2016Byzantine] p.2). `walkingWeakByzantine` and `walkingStrongByzantine` are the engine's
meanings with one conjunct added inside the same `∃ F`: every agent of `F` stays on its node or
moves to a neighbour in every round. Each implies the engine's meaning
(`walkingWeakByzantine_execOk_imp`, `walkingStrongByzantine_execOk_imp`), and the guard `isNone`
is the engine's (so the admitted instances are the same).

**Since engine task #355 (ruling 4 Dec 2026) the engine's meanings walk too** (engine finding
GA-byz-move fixed): `Faults.WeakByzantine.meaning` and `Faults.StrongByzantine.meaning` carry the
same walking conjunct in `execOk` and `execOkG`. So the walking meanings here *are* the engine's
(`walkingWeakByzantine_eq`, `walkingStrongByzantine_eq`, by `rfl`; hub task #1411), the parts here
are the generated parts (`parts_weakU_eq_generated`, `parts_strongU_eq_generated`), and the `f = 1`
members are the generated models (`model_weakU_one`, `model_strongU_one`). The names
`walkingWeakByzantine`, `walkingStrongByzantine` are kept, as the previews cite them.

**The good agents** of an instance are its first `goodCount` agents (`goodTeamOf`); the
Byzantine agents are a set `F` of at most `crashes = f` agents outside them
(`Faults.WeakByzantine.meaning`, `Faults.StrongByzantine.meaning`), and every agent outside `F`
follows the program. So `team ≤ good + f` (the class of `FaultBudget.lean`) says that every agent
that is not good may be Byzantine.

**Relation to the generated variants** (FOLLOW-UP #54, (b)):

* the parts are the generated parts with local communication and the walking faults meaning:
  `parts_weakU_eq`, `parts_strongU_eq` (by `rfl`; FOLLOW-UP #54 16:51, correction (1)); since
  engine task #355 the generated faults meaning walks too, so the parts are the generated parts
  (`parts_weakU_eq_generated`, `parts_strongU_eq_generated`) and the `f = 1` member is the
  generated model (`model_weakU_one`, `model_strongU_one`), all by `rfl` (hub task #1411);
* the generated axes are the `f = 1` axes: `axes_weakU_one`, `axes_strongU_one` (by `rfl`; since
  hub task #100 the generated variants have local communication, so the earlier difference
  `communication := .none` is gone);
* the known-size member differs from the unknown-size one only in `knowledge`:
  `axes_weakK_unknown`, `axes_strongK_unknown` (by `rfl`), and it is the `withBoundFixed` branch:
  `model_weakK_eq`, `model_strongK_eq` (by `rfl`).

**Non-vacuity** (FOLLOW-UP #54, (c)): for every budget `f` and every `k ≥ 1`, the class of
`k` good agents (`ExactClass`) of every family has an admitted instance, covered by a real
program. The walking conjunct changes nothing here: admission and coverage do not read the faults'
`execOk` (re-checked, FOLLOW-UP #54 16:51), and an execution without Byzantine agents (`F = ∅`)
meets the walking meaning exactly when it meets the engine's (`walkingWeakByzantine_execOk_empty`,
`walkingStrongByzantine_execOk_empty`): the walking conjunct is vacuous on `F = ∅` (`FwU_inhabited`, `FwK_inhabited`, `FsU_inhabited`, `FsK_inhabited`): the dispersed ring
of `k + 3` nodes with `k` agents, all good, run by the activation counter
(`Compose.activationCounterProgram`); so the impossibility
shapes of the preview are not vacuous (`GoodInhabited`, at the `k f` of each statement).

**Checks of the engine against the papers** (FOLLOW-UP #54, "checks to report"):

* *Weakly Byzantine agents report their true label*: `Faults.WeakByzantine.meaning` requires
  `reportedLabel e t i = vis w i` for every agent and round (the label in the light is the
  instance's label), as [Dieudonne2014Mischief] p.1:3: a weakly Byzantine agent can do what a
  strong one does "except changing its label".
* *Strongly Byzantine agents may forge a good agent's label* (the check before stating E3):
  `Faults.StrongByzantine.meaning` constrains the agents of `F` in no way after round `0`; their
  light, label included, is the adversary's from round `1` on. In round `0` every agent carries its
  own (distinct) label, but the start is dispersed, so no agent is on a node with another one in
  round `0` and no round-`0` label is ever seen. The executions EX1 and EX2 of the proof of
  Theorem 4.7 (p.1:25-26: the faulty agents "are also labeled `0, …, f − 1` throughout the
  execution", on distinct nodes of a ring) are therefore executions of the engine.
* *Dormant agents* ("A dormant agent is woken up by the first agent that visits its starting
  node", p.1:3; [Bouchard2016Byzantine] p.2): **not modelled here**; in these families the timing
  `sync` reads `IsFSync` (every agent is active in every round from round `0`), and the start
  meaning `delay` guards nothing under it, so every agent wakes up in round `0`. The model gap is
  closed by `FaultBudgetWakeModels.lean` (hub task #107): the wake-run families `FwUW`, `FwKW`,
  `FsUW`, `FsKW` over `composeTW`, at which the generated rows are bound, except the known-size
  strongly Byzantine lower bound, which is bound at `FsK` (simultaneous start, no `stop`; `goodQuestionOnFrom_FsK`). The impossibilities are
  unaffected: the executions of the proofs of Theorems 3.11 and 4.7 wake every agent "in the same
  round" (p.1:16).
* *Byzantine moves* (F3, fixed here by FOLLOW-UP #54 16:51, correction (1), and in the engine by
  task #355): the agents of `F` walk (`walkingWeakByzantine`, `walkingStrongByzantine`), as the
  papers' Byzantine agent, which "can choose an arbitrary port when it moves" (p.1:3). So neither
  side is stated against a larger adversary than the papers'. Before 4 Dec 2026 the engine's
  meanings, and so the generated variants, let the agents of `F` jump; engine task #355 added the
  walking conjunct to them, and hub task #1411 checked the consumers: the walking meanings here
  equal the engine's (`walkingWeakByzantine_eq`, `walkingStrongByzantine_eq`), and the `f = 1`
  members equal the generated models (`model_weakU_one`, `model_strongU_one`). The generated
  variants' Byzantine agents walk.
* *The programs know `D`*, the port bound of the instance (the engine's convention for every
  variant of the family). This gives the impossibilities' algorithms no knowledge the papers'
  proofs deny them: the proof of Theorem 3.11 uses the graphs `G_{k,4}` and `G_{k,4t+2}`, which are
  both `(3k − 1)`-regular ([Dieudonne2014Mischief] p.1:16), so they have the same port bound; the
  proof of Theorem 4.7 uses one ring (p.1:25-26).

Status: definitions and their checks; no claim of the survey is proved here. The generated rows
now exist in `Formalization/Claims/GatheringGraphs/{WeakByzantine,Byzantine}.lean` and are bound in
`Formalization/Bound/GatheringGraphs/{WeakByzantine,Byzantine}.lean` to the wake-up families
`FaultBudgetWakeModels.lean` (and `FsK` here for the known-size strongly Byzantine lower bound):
the lower bounds and tight teams are PROVED in `Rows/ByzantineTeam.lean`, the upper rows in
`Rows/ByzantineBudget.lean`. Over the families of this file (`FwU`, `FwK`, `FsU`, `FsK`, simultaneous
start) the unknown-size lower bound
`obligation_lb_Dieudonne2014Mischief_weak_byzantine_0_at_model` is REFUTED at `f = 1`
(`FaultBudget/WeakLower.lean`, `not_goodQuestionOn_FwU`), as is the tight weak row; the known-size
strongly Byzantine lower bound is PROVED (`FaultBudget/StrongLower.lean`), and the two strongly
Byzantine unknown-size previews are NOT SETTLED without the stop.
-/

namespace MobilityMatters.Survey.GatheringGraphs.FaultBudgetModels

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.GatheringGraphs.Models

/-! ## The axes -/

/-- The axes of the **weakly Byzantine, unknown size** member with budget `f`: the generated
`axes_weak_byzantine` with `crashes := f` and local communication. -/
def axes_weakU (f : ℕ) : GraphAgentAxes :=
  { axes_weak_byzantine with
    crashes := f
    communication := .local
    faultsConsistent := by intro h; cases h }

/-- The axes of the **weakly Byzantine, known size** member with budget `f`: `axes_weakU f` with
`knowledge := .boundN` (the team builder's bounded branch; the family keeps the bound exact). -/
def axes_weakK (f : ℕ) : GraphAgentAxes :=
  { axes_weakU f with knowledge := .boundN }

/-- The axes of the **strongly Byzantine, unknown size** member with budget `f`: the generated
`axes_byzantine` with `crashes := f` and local communication. -/
def axes_strongU (f : ℕ) : GraphAgentAxes :=
  { axes_byzantine with
    crashes := f
    communication := .local
    faultsConsistent := by intro h; cases h }

/-- The axes of the **strongly Byzantine, known size** member with budget `f`. -/
def axes_strongK (f : ℕ) : GraphAgentAxes :=
  { axes_strongU f with knowledge := .boundN }

/-! ## The walking Byzantine adversary (FOLLOW-UP #54 16:51, correction (1)) -/

/-- **Weakly Byzantine agents that walk**: the engine's `Faults.WeakByzantine.meaning` with one
conjunct added inside the same `∃ F`: in every round every agent of `F` stays on its node or
moves to a neighbour (the papers' Byzantine agent "can choose an arbitrary port when it moves",
[Dieudonne2014Mischief] p.1:3). The guard `isNone` is the engine's. -/
def walkingWeakByzantine :
    MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.Meaning :=
  { MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.WeakByzantine.meaning with
    execOk := fun c vis {w} {p} h e => ∃ F : Set (Fin p.agents),
        MobilityMatters.Common.AtMostFaulty c F ∧
          (∀ t i, i ∉ F → e.FollowsStep t i) ∧
          (∀ t i, reportedLabel e t i = vis w (Fin.cast h i)) ∧
          (∀ i ∈ F, i ∉ goodTeamOf (p := p) (w := w)) ∧
          (∀ t, ∀ i ∈ F, agentPosition e (t + 1) i = agentPosition e t i ∨
            w.H.Adj (agentPosition e t i) (agentPosition e (t + 1) i)) }

/-- **Strongly Byzantine agents that walk**: the engine's `Faults.StrongByzantine.meaning` with
the same walking conjunct inside the same `∃ F` (labels may still be forged). -/
def walkingStrongByzantine :
    MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.Meaning :=
  { MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.StrongByzantine.meaning with
    execOk := fun c _ {w} {p} _ e => ∃ F : Set (Fin p.agents),
        MobilityMatters.Common.AtMostFaulty c F ∧
          (∀ t i, i ∉ F → e.FollowsStep t i) ∧
          (∀ i ∈ F, i ∉ goodTeamOf (p := p) (w := w)) ∧
          (∀ t, ∀ i ∈ F, agentPosition e (t + 1) i = agentPosition e t i ∨
            w.H.Adj (agentPosition e t i) (agentPosition e (t + 1) i)) }

/-- The walking weakly Byzantine meaning implies the engine's. -/
theorem walkingWeakByzantine_execOk_imp (c : ℕ)
    (vis : (w : GraphAgentInstance) → Fin w.team → Option ℕ)
    {w : GraphAgentInstance} {p : GraphAgentProgram} (h : p.agents = w.team)
    (e : MobilityMatters.Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w))
    (hw : walkingWeakByzantine.execOk c vis h e) :
    MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.WeakByzantine.meaning.execOk
      c vis h e := by
  exact hw

/-- The walking strongly Byzantine meaning implies the engine's. -/
theorem walkingStrongByzantine_execOk_imp (c : ℕ)
    (vis : (w : GraphAgentInstance) → Fin w.team → Option ℕ)
    {w : GraphAgentInstance} {p : GraphAgentProgram} (h : p.agents = w.team)
    (e : MobilityMatters.Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w))
    (hw : walkingStrongByzantine.execOk c vis h e) :
    MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.StrongByzantine.meaning.execOk
      c vis h e := by
  exact hw

/-- **The walking weakly Byzantine meaning is the engine's** (since engine task #355 the engine's
meaning carries the walking conjunct; hub task #1411). -/
theorem walkingWeakByzantine_eq :
    walkingWeakByzantine =
      MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.WeakByzantine.meaning :=
  rfl

/-- **The walking strongly Byzantine meaning is the engine's** (engine task #355; hub task #1411). -/
theorem walkingStrongByzantine_eq :
    walkingStrongByzantine =
      MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.StrongByzantine.meaning :=
  rfl

/-- The guards are the engine's. -/
theorem walkingWeakByzantine_isNone :
    walkingWeakByzantine.isNone =
      MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.WeakByzantine.meaning.isNone :=
  rfl

/-- The guards are the engine's. -/
theorem walkingStrongByzantine_isNone :
    walkingStrongByzantine.isNone =
      MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.StrongByzantine.meaning.isNone :=
  rfl

/-- **Without Byzantine agents the walking conjunct is vacuous**: an execution in which every
agent follows the program and reports its true label meets the walking weakly Byzantine meaning
(with `F = ∅`). -/
theorem walkingWeakByzantine_execOk_empty (c : ℕ)
    (vis : (w : GraphAgentInstance) → Fin w.team → Option ℕ)
    {w : GraphAgentInstance} {p : GraphAgentProgram} (h : p.agents = w.team)
    (e : MobilityMatters.Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w))
    (hfol : ∀ t i, e.FollowsStep t i)
    (hlab : ∀ t i, reportedLabel e t i = vis w (Fin.cast h i)) :
    walkingWeakByzantine.execOk c vis h e :=
  ⟨∅, MobilityMatters.Common.AtMostFaulty.empty c, fun t i _ => hfol t i, hlab,
    fun _ hi => hi.elim, fun _ _ hi => hi.elim⟩

/-- **Without Byzantine agents the walking conjunct is vacuous** (strongly Byzantine). -/
theorem walkingStrongByzantine_execOk_empty (c : ℕ)
    (vis : (w : GraphAgentInstance) → Fin w.team → Option ℕ)
    {w : GraphAgentInstance} {p : GraphAgentProgram} (h : p.agents = w.team)
    (e : MobilityMatters.Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w))
    (hfol : ∀ t i, e.FollowsStep t i) :
    walkingStrongByzantine.execOk c vis h e :=
  ⟨∅, MobilityMatters.Common.AtMostFaulty.empty c, fun t i _ => hfol t i,
    fun _ hi => hi.elim, fun _ _ hi => hi.elim⟩

/-! ## The parts (they do not depend on `f`: the budget is the routing field `crashes`) -/

/-- The parts of the weakly Byzantine members, unknown size: the generated parts with the meaning
of local communication and the walking adversary. -/
noncomputable def parts_weakU : Parts :=
  { parts_weak_byzantine with
    communication := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Local.meaning
    faults := walkingWeakByzantine }

/-- The parts of the weakly Byzantine members, known size. -/
noncomputable def parts_weakK : Parts :=
  { parts_weakU with
    knowledge := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.BoundN.meaning }

/-- The parts of the strongly Byzantine members, unknown size: the generated parts with local
communication and the walking adversary. -/
noncomputable def parts_strongU : Parts :=
  { parts_byzantine with
    communication := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Local.meaning
    faults := walkingStrongByzantine }

/-- The parts of the strongly Byzantine members, known size. -/
noncomputable def parts_strongK : Parts :=
  { parts_strongU with
    knowledge := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.BoundN.meaning }

/-! ## The models -/

/-- The weakly Byzantine model with budget `f`, unknown size. -/
noncomputable def model_weakU (f : ℕ) : Model :=
  composeT (axes_weakU f) familyGoal false parts_weakU

/-- The weakly Byzantine model with budget `f`, known size (instances `(w, N)`). -/
noncomputable def model_weakK (f : ℕ) : Model :=
  composeT (axes_weakK f) familyGoal false parts_weakK

/-- The strongly Byzantine model with budget `f`, unknown size. -/
noncomputable def model_strongU (f : ℕ) : Model :=
  composeT (axes_strongU f) familyGoal false parts_strongU

/-- The strongly Byzantine model with budget `f`, known size (instances `(w, N)`). -/
noncomputable def model_strongK (f : ℕ) : Model :=
  composeT (axes_strongK f) familyGoal false parts_strongK

/-! ## The four families -/

/-- **Weakly Byzantine agents, unknown size**: the good agents are the instance's `goodCount`. -/
noncomputable def FwU : FaultFamily where
  model := model_weakU
  good _ w := GraphAgentInstance.goodCount w
  toldSize _ _ := True

/-- **Weakly Byzantine agents, known size**: the instance is `(w, N)`, the agents are told
`N = n` exactly. -/
noncomputable def FwK : FaultFamily where
  model := model_weakK
  good _ w := (w : GraphAgentInstance × ℕ).1.goodCount
  toldSize _ w := (w : GraphAgentInstance × ℕ).2 = instanceSize (w : GraphAgentInstance × ℕ).1

/-- **Strongly Byzantine agents, unknown size**. -/
noncomputable def FsU : FaultFamily where
  model := model_strongU
  good _ w := GraphAgentInstance.goodCount w
  toldSize _ _ := True

/-- **Strongly Byzantine agents, known size**: the agents are told `N = n` exactly. -/
noncomputable def FsK : FaultFamily where
  model := model_strongK
  good _ w := (w : GraphAgentInstance × ℕ).1.goodCount
  toldSize _ w := (w : GraphAgentInstance × ℕ).2 = instanceSize (w : GraphAgentInstance × ℕ).1

/-! ## Relation to the generated variants (FOLLOW-UP #54, (b)) -/

/-- (i) The parts of the weakly Byzantine members are the generated parts with local
communication and the walking adversary, and nothing else (FOLLOW-UP #54 16:51, correction (1)). -/
theorem parts_weakU_eq :
    parts_weakU =
      { parts_weak_byzantine with
        communication :=
          MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Local.meaning
        faults := walkingWeakByzantine } :=
  rfl

/-- (ii) The generated axes are the `f = 1` axes (local communication in both since hub task
#100). -/
theorem axes_weakU_one : axes_weakU 1 = axes_weak_byzantine :=
  rfl

/-- (i) The parts of the strongly Byzantine members are the generated parts with local
communication and the walking adversary, and nothing else. -/
theorem parts_strongU_eq :
    parts_strongU =
      { parts_byzantine with
        communication :=
          MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Local.meaning
        faults := walkingStrongByzantine } :=
  rfl

/-- (ii) The generated axes are the `f = 1` axes (local communication in both since hub task
#100). -/
theorem axes_strongU_one : axes_strongU 1 = axes_byzantine :=
  rfl

/-- (iii) **The parts are the generated parts** (hub task #1411): the generated parts have local
communication (hub task #100) and the walking faults meaning (engine task #355). -/
theorem parts_weakU_eq_generated : parts_weakU = parts_weak_byzantine :=
  rfl

/-- (iii) **The parts are the generated parts** (strongly Byzantine; hub task #1411). -/
theorem parts_strongU_eq_generated : parts_strongU = parts_byzantine :=
  rfl

/-- (iv) **The `f = 1` member is the generated model** `model_weak_byzantine` (hub task #1411):
its Byzantine agents walk. -/
theorem model_weakU_one : model_weakU 1 = model_weak_byzantine :=
  rfl

/-- (iv) **The `f = 1` member is the generated model** `model_byzantine` (hub task #1411). -/
theorem model_strongU_one : model_strongU 1 = model_byzantine :=
  rfl

/-- The known-size axes differ from the unknown-size ones only in the knowledge. -/
theorem axes_weakK_unknown (f : ℕ) : { axes_weakK f with knowledge := .none } = axes_weakU f :=
  rfl

/-- The known-size axes differ from the unknown-size ones only in the knowledge. -/
theorem axes_strongK_unknown (f : ℕ) :
    { axes_strongK f with knowledge := .none } = axes_strongU f :=
  rfl

/-- The known-size member is the `withBoundFixed` branch of the team builder. -/
theorem model_weakK_eq (f : ℕ) :
    model_weakK f =
      { withBoundFixed (composeU (axes_weakK f) familyGoal false parts_weakK) with
        teamAt := fun _ w => w.1.team
        coloursAt := fun a w =>
          (composeU (axes_weakK f) familyGoal false parts_weakK).coloursAt (a.1 w.2) w.1 } :=
  rfl

/-- The known-size member is the `withBoundFixed` branch of the team builder. -/
theorem model_strongK_eq (f : ℕ) :
    model_strongK f =
      { withBoundFixed (composeU (axes_strongK f) familyGoal false parts_strongK) with
        teamAt := fun _ w => w.1.team
        coloursAt := fun a w =>
          (composeU (axes_strongK f) familyGoal false parts_strongK).coloursAt (a.1 w.2) w.1 } :=
  rfl

/-- The unknown-size members are the uniform branch of the team builder. -/
theorem model_weakU_eq (f : ℕ) :
    model_weakU f = composeU (axes_weakU f) familyGoal false parts_weakU :=
  rfl

/-- The unknown-size members are the uniform branch of the team builder. -/
theorem model_strongU_eq (f : ℕ) :
    model_strongU f = composeU (axes_strongU f) familyGoal false parts_strongU :=
  rfl

/-- The members carry the generated variants' assumptions, for every budget. -/
theorem model_weakU_assumptions (f : ℕ) :
    (model_weakU f).assumptions = model_weak_byzantine.assumptions :=
  rfl

theorem model_weakK_assumptions (f : ℕ) :
    (model_weakK f).assumptions = model_weak_byzantine.assumptions :=
  rfl

theorem model_strongU_assumptions (f : ℕ) :
    (model_strongU f).assumptions = model_byzantine.assumptions :=
  rfl

theorem model_strongK_assumptions (f : ℕ) :
    (model_strongK f).assumptions = model_byzantine.assumptions :=
  rfl

/-! ## Non-vacuity (FOLLOW-UP #54, (c)) -/

/-- The **dispersed ring** of `k + 3` nodes with `k` agents on the nodes `0, …, k - 1`, labels
`0, …, k - 1`, all good. -/
def ringDisp (k : ℕ) (hk : 1 ≤ k) : GraphAgentInstance where
  n := k + 3
  D := 2
  G := MobilityMatters.Survey.Dispersion.RingTimeLower.ringPG k
  H := SimpleGraph.cycleGraph (k + 3)
  hAdj := inferInstance
  compat := (MobilityMatters.Survey.Dispersion.RingTimeLower.ringInst k 1 le_rfl).compat
  team := k
  hteam := hk
  start := fun i => ⟨i.val, by omega⟩
  labels := fun i => i.val
  blackHole := 0
  goodCount := k
  hgoodCount := le_rfl
  weights := fun _ => 0
  treasure := 0

/-- The dispersed ring is well formed for the weakly Byzantine axes, for every budget. -/
theorem ringDisp_ok_weak (f k : ℕ) (hk : 1 ≤ k) :
    parts_weakU.instanceOk (axes_weakU f) (ringDisp k hk) := by
  have hconn : (SimpleGraph.cycleGraph (k + 3)).Connected :=
    SimpleGraph.cycleGraph_connected (n := k + 2)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ComposeFacts.countable_ok _, rfl,
    LabelSpaceOk.of_zero _ _ rfl⟩
  · exact hk
  · intro a b hab; exact Fin.val_injective hab
  · intro i; exact Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)
  · exact ⟨hk, le_rfl, fun h => by cases h⟩
  · intro a b hab; exact Fin.ext (congrArg (fun x : Fin (k + 3) => x.val) hab)
  · exact hconn
  · intro _; exact hconn
  · intro _ u v huv; exact huv.symm
  · exact hk

/-- The dispersed ring is well formed for the strongly Byzantine axes, for every budget. -/
theorem ringDisp_ok_strong (f k : ℕ) (hk : 1 ≤ k) :
    parts_strongU.instanceOk (axes_strongU f) (ringDisp k hk) := by
  have hconn : (SimpleGraph.cycleGraph (k + 3)).Connected :=
    SimpleGraph.cycleGraph_connected (n := k + 2)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ComposeFacts.countable_ok _, rfl,
    LabelSpaceOk.of_zero _ _ rfl⟩
  · exact hk
  · intro a b hab; exact Fin.val_injective hab
  · intro i; exact Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)
  · exact ⟨hk, le_rfl, fun h => by cases h⟩
  · intro a b hab; exact Fin.ext (congrArg (fun x : Fin (k + 3) => x.val) hab)
  · exact hconn
  · intro _; exact hconn
  · intro _ u v huv; exact huv.symm
  · exact hk

/-- The activation counter is admissible for the parts with local communication. -/
theorem counter_admissible_local (X : Parts)
    (hX : X.communication =
      MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Local.meaning) :
    X.uniformAdmissible activationCounterProgram := by
  intro h
  rw [hX] at h
  exact (MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Local.isNone_iff.mp
    h).elim

/-- **Non-vacuity, `FwU`**: for every budget and every `k ≥ 1`, the class of exactly `k` good
agents has an admitted instance, covered by the activation counter. -/
theorem FwU_inhabited (f k : ℕ) (hk : 1 ≤ k) :
    QuestionOnT.Inhabited (FwU.model f) (FwU.ExactClass f k) .finite := by
  refine ⟨⟨activationCounterProgram, counter_admissible_local _ rfl⟩, 0, ringDisp k hk,
    (Covers_finite _ _ _ _).2 ⟨(Nat.max_eq_right hk).symm, ringDisp_ok_weak f k hk⟩,
    rfl, Nat.le_add_right _ _, trivial⟩

/-- **Non-vacuity, `FsU`**. -/
theorem FsU_inhabited (f k : ℕ) (hk : 1 ≤ k) :
    QuestionOnT.Inhabited (FsU.model f) (FsU.ExactClass f k) .finite := by
  refine ⟨⟨activationCounterProgram, counter_admissible_local _ rfl⟩, 0, ringDisp k hk,
    (Covers_finite _ _ _ _).2 ⟨(Nat.max_eq_right hk).symm, ringDisp_ok_strong f k hk⟩,
    rfl, Nat.le_add_right _ _, trivial⟩

/-- **Non-vacuity, `FwK`**: the instance is the dispersed ring told its exact size `k + 3`. -/
theorem FwK_inhabited (f k : ℕ) (hk : 1 ≤ k) :
    QuestionOnT.Inhabited (FwK.model f) (FwK.ExactClass f k) .finite := by
  refine ⟨BoundedFamily.constant _ ⟨activationCounterProgram, counter_admissible_local _ rfl⟩, 0,
    (ringDisp k hk, k + 3),
    (Covers_finite _ _ _ _).2 ⟨le_rfl, (Nat.max_eq_right hk).symm, ringDisp_ok_weak f k hk⟩,
    rfl, Nat.le_add_right _ _, rfl⟩

/-- **Non-vacuity, `FsK`**. -/
theorem FsK_inhabited (f k : ℕ) (hk : 1 ≤ k) :
    QuestionOnT.Inhabited (FsK.model f) (FsK.ExactClass f k) .finite := by
  refine ⟨BoundedFamily.constant _ ⟨activationCounterProgram, counter_admissible_local _ rfl⟩, 0,
    (ringDisp k hk, k + 3),
    (Covers_finite _ _ _ _).2 ⟨le_rfl, (Nat.max_eq_right hk).symm, ringDisp_ok_strong f k hk⟩,
    rfl, Nat.le_add_right _ _, rfl⟩

/-- The classes of the impossibilities of the preview are inhabited for every `f ≥ 1`:
`f + 1` good agents, weakly Byzantine, unknown size (E1). -/
theorem FwU_goodInhabited_succ : GoodInhabited FwU (fun f => f + 1) :=
  fun f _ => FwU_inhabited f (f + 1) (Nat.le_add_left _ _)

/-- `f` good agents, strongly Byzantine, known size (E3). -/
theorem FsK_goodInhabited_self : GoodInhabited FsK (fun f => f) :=
  fun f hf => FsK_inhabited f f hf

/-- `f + 1` good agents, strongly Byzantine, unknown size (E4). -/
theorem FsU_goodInhabited_succ : GoodInhabited FsU (fun f => f + 1) :=
  fun f _ => FsU_inhabited f (f + 1) (Nat.le_add_left _ _)

end MobilityMatters.Survey.GatheringGraphs.FaultBudgetModels
