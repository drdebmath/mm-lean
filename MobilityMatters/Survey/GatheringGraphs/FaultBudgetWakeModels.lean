module

public import MobilityMatters.Survey.GatheringGraphs.FaultBudgetModels
public import MobilityMatters.Assemble.GraphAgents.DormantWakeUp

@[expose] public section

/-!
# The Byzantine-gathering families with dormant agents (hub task #107, D2)

NOT GENERATED. Additive (Step 1 contract #107, D2, approved 9 Dec 2026 07:3x):
`FaultBudgetModels.lean` and every generated model stay IDENTICAL. The four families of
`FaultBudgetModels` (task #54) over the dormant/wake-up builder `composeTW`
(`Assemble/GraphAgents/DormantWakeUp.lean`): same axes, same parts, same `good` and `toldSize`;
only the runs change, from the simultaneous start to the papers' wake-up by the adversary or by
the first visitor ([Dieudonne2014Mischief] p.1:3; [Bouchard2016Byzantine] p.2), with the time
counted from the first good wake-up.

| family | model `f ↦ …` | old family |
|---|---|---|
| `FwUW` | `model_weakUW f` | `FwU` |
| `FwKW` | `model_weakKW f` (instances `(w, N)`, `N = n` told) | `FwK` |
| `FsUW` | `model_strongUW f` | `FsU` |
| `FsKW` | `model_strongKW f` (instances `(w, N)`, `N = n` told) | `FsK` |

| item | Lean name | status |
|---|---|---|
| assumptions equal the old ones (hence the claims' `assumptions_byzantine` / `assumptions_weak_byzantine`, through `model_*_assumptions` of `FaultBudgetModels` and the preview's `intended_F*_assumptions`, by `rfl`; not restated here to keep the import closure small) | `model_*W_assumptions` | PROVED (`rfl`) |
| `admits` equals the old one | `model_*W_admits` | PROVED (`Iff.rfl`) |
| distinct starts (condition on (b)) | `weak_start_injective`, `strong_start_injective` | PROVED |
| F3: claims over wake runs imply the old claims | `F*_goodClaimOn_of_W` | PROVED |
| F3: old impossibilities hold over wake runs | `F*W_goodQuestionOn`, `F*W_goodQuestionOnFrom` | PROVED |
| non-vacuity (`GoodInhabited`, exact and at-least classes) | `F*W_inhabited`, `F*W_atLeast_inhabited`, `FwUW_goodInhabited_succ`, `FsKW_goodInhabited_self`, `FsUW_goodInhabited_succ` | PROVED |
| D3: the optimality rows at `(FwUW, FwKW)`, `(FsUW, FsKW)` give only the two claim halves of the old bodies | `optimal_team_weak_byzantine_W_imp`, `optimal_team_byzantine_W_imp` | PROVED (claim halves only: the weak lower half `GoodQuestionOn FwU (f + 1)` is false at `f = 1`, so the weak `_W_imp` does not imply the old body) |
| D3: their lower halves follow from the old lower bounds | `optimal_team_weak_byzantine_W_lower`, `optimal_team_byzantine_W_lower` | PROVED; the weak one has a FALSE hypothesis (`GoodQuestionOn FwU (f + 1)` is refuted at `f = 1` by `FaultBudget/WeakLower.lean`, `not_goodQuestionOn_FwU`; `GoodQuestionOn FwUW (f + 1)` is NOT SETTLED), the strong one is conditional on E3 (PROVED, `FaultBudget/StrongLower.lean`) and E4 (`GoodQuestionOn FsU (f + 1)`, NOT SETTLED without the stop) |
| the claim halves [Dieudonne2014Mischief] Thms 3.6, 3.10; [Bouchard2016Byzantine] Thms 3.3, 4.3 over `F*W` | `GoodClaimOn FwUW (f+2)`, `GoodClaimOn FwKW 1`, `GoodClaimOn FsKW (f+1)`, `GoodClaimOn FsUW (f+2)` | PROVED: `dieudonne310_holds`, `dieudonne36_holds`, `bouchard33_holds`, `bouchard43_holds` (in `FaultBudget/`), and the strict versions `dieudonne310_strict`, `dieudonne36_strict`, `bouchard33_strict`, `bouchard43_strict` with the common first declaration; booked by `Rows/ByzantineBudget.lean` and `Rows/ByzantineTeam.lean` |

The rows themselves now exist in `Formalization/Claims/GatheringGraphs/WeakByzantine.lean` and
`Byzantine.lean` (generated 25 Dec 2026) and are bound in
`Formalization/Bound/GatheringGraphs/{WeakByzantine,Byzantine}.lean` to these wake-run families:
`FwUW`, `FwKW`, `FsUW`, `FsKW` for the optimality rows and the unknown-size lower bounds (which take
a `stop` argument, the common FIRST declaration), and `FsK` for the known-size strongly Byzantine
lower bound. The tight rows and lower bounds are PROVED in `Rows/ByzantineTeam.lean`, the upper
rows in `Rows/ByzantineBudget.lean`. The lower-bound row E1 over the old family `FwU` is refuted at
`f = 1` (`FaultBudget/WeakLower.lean`, `not_goodQuestionOn_FwU`); over the wake runs with the stop
it is PROVED (`strictQuestionOn_FwUW`).
-/

namespace MobilityMatters.Survey.GatheringGraphs.FaultBudgetWakeModels

open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.GatheringGraphs.Models
open MobilityMatters.Survey.GatheringGraphs.FaultBudgetModels

/-! ## The models over wake runs -/

/-- Weakly Byzantine, unknown size, budget `f`, dormant agents. -/
noncomputable def model_weakUW (f : ℕ) : Model :=
  composeTW (axes_weakU f) familyGoal parts_weakU

/-- Weakly Byzantine, known size (instances `(w, N)`), budget `f`, dormant agents. -/
noncomputable def model_weakKW (f : ℕ) : Model :=
  composeTW (axes_weakK f) familyGoal parts_weakK

/-- Strongly Byzantine, unknown size, budget `f`, dormant agents. -/
noncomputable def model_strongUW (f : ℕ) : Model :=
  composeTW (axes_strongU f) familyGoal parts_strongU

/-- Strongly Byzantine, known size (instances `(w, N)`), budget `f`, dormant agents. -/
noncomputable def model_strongKW (f : ℕ) : Model :=
  composeTW (axes_strongK f) familyGoal parts_strongK

/-! ## The four families (same `good` and `toldSize` as `FwU`, `FwK`, `FsU`, `FsK`) -/

/-- **Weakly Byzantine agents, unknown size, dormant agents**: the wake-run counterpart of
`FwU`. The `model` is `model_weakUW` (`composeTW` over `axes_weakU`, `familyGoal` and
`parts_weakU`), so runs use the papers' wake-up by the first visitor instead of a simultaneous
start, with time counted from the first good wake-up. The `good` and `toldSize` fields are the
same as in `FwU`: `good _ w` is `w.goodCount`, the number of good (first) agents of the
instance `w`, the remaining agents being faulty within the budget `f` of `axes_weakU f`, and
`toldSize _ _` is `True`, i.e. no size is told to the agents and instances are plain
`GraphAgentInstance`s, not pairs `(w, N)`. -/
noncomputable def FwUW : FaultFamily where
  model := model_weakUW
  good _ w := GraphAgentInstance.goodCount w
  toldSize _ _ := True

/-- **Weakly Byzantine agents, known size, dormant agents**: the wake-run counterpart of
`FwK`. The `model` is `model_weakKW` (`composeTW` over `axes_weakK`, `familyGoal` and
`parts_weakK`), so runs use wake-up by the first visitor instead of a simultaneous start.
Instances are pairs `(w, N)`: `good _ (w, N)` is `w.goodCount`, the number of good agents of
the underlying instance `w`, and `toldSize _ (w, N)` requires `N = instanceSize w`, i.e. the
agents are told the exact number of nodes `n`, as in `FwK`. -/
noncomputable def FwKW : FaultFamily where
  model := model_weakKW
  good _ w := (w : GraphAgentInstance × ℕ).1.goodCount
  toldSize _ w := (w : GraphAgentInstance × ℕ).2 = instanceSize (w : GraphAgentInstance × ℕ).1

/-- **Strongly Byzantine agents, unknown size, dormant agents**: the wake-run counterpart of
`FsU`. The `model` is `model_strongUW` (`composeTW` over `axes_strongU`, `familyGoal` and
`parts_strongU`), so runs use the papers' wake-up instead of a simultaneous start. The `good`
and `toldSize` fields are the same as in `FsU`: `good _ w` is `w.goodCount`, the number of good
(first) agents of the instance `w`, the remaining agents being faulty within the budget `f` of
`axes_strongU f`, and `toldSize _ _` is `True`, i.e. no size is told and instances are plain
`GraphAgentInstance`s. -/
noncomputable def FsUW : FaultFamily where
  model := model_strongUW
  good _ w := GraphAgentInstance.goodCount w
  toldSize _ _ := True

/-- **Strongly Byzantine agents, known size, dormant agents**: the wake-run counterpart of
`FsK`. The `model` is `model_strongKW` (`composeTW` over `axes_strongK`, `familyGoal` and
`parts_strongK`), so runs use wake-up by the first visitor instead of a simultaneous start.
Instances are pairs `(w, N)`: `good _ (w, N)` is `w.goodCount`, the number of good agents of
the underlying instance `w`, and `toldSize _ (w, N)` requires `N = instanceSize w`, i.e. the
agents are told the exact number of nodes `n`, as in `FsK`. -/
noncomputable def FsKW : FaultFamily where
  model := model_strongKW
  good _ w := (w : GraphAgentInstance × ℕ).1.goodCount
  toldSize _ w := (w : GraphAgentInstance × ℕ).2 = instanceSize (w : GraphAgentInstance × ℕ).1

/-! ## The shape of the members -/

/-- `model_weakUW f` unfolds to `composeUW` on the same `axes_weakU f`, `familyGoal` and
`parts_weakU` as the old model: the unknown-size branch of `composeTW`, where the knowledge
does not fix a bound, so no `withBoundFixed` wrapper is applied. The only difference from the
old `model_weakU f` is the wake-run readings of `composeUW` (dormant agents woken by the
first visitor), not the axes, goal or parts. Proved by `rfl`. -/
theorem model_weakUW_eq (f : ℕ) :
    model_weakUW f = composeUW (axes_weakU f) familyGoal parts_weakU := rfl

/-- `model_strongUW f` unfolds to `composeUW` on the same `axes_strongU f`, `familyGoal` and
`parts_strongU` as the old model: the unknown-size branch of `composeTW`, where the knowledge
does not fix a bound, so no `withBoundFixed` wrapper is applied. The only difference from the
old `model_strongU f` is the wake-run readings of `composeUW` (dormant agents woken by the
first visitor), not the axes, goal or parts. Proved by `rfl`. -/
theorem model_strongUW_eq (f : ℕ) :
    model_strongUW f = composeUW (axes_strongU f) familyGoal parts_strongU := rfl

/-- `model_weakKW f` unfolds to the known-size branch of `composeTW`: `withBoundFixed` applied
to `composeUW (axes_weakK f) familyGoal parts_weakK`, with `teamAt` and `coloursAt` reindexed
by the pair `(w, N)` — the team is `w.1.team` and a colour is read from `w.1` at the index
`a.1 w.2`. This is the same shape as the old `model_weakK f` (`composeT`'s `withBoundFixed`
branch), with only the wake-run readings of `composeUW` changed. Proved by `rfl`. -/
theorem model_weakKW_eq (f : ℕ) :
    model_weakKW f =
      { withBoundFixed (composeUW (axes_weakK f) familyGoal parts_weakK) with
        teamAt := fun _ w => w.1.team
        coloursAt := fun a w =>
          (composeUW (axes_weakK f) familyGoal parts_weakK).coloursAt (a.1 w.2) w.1 } := rfl

/-- `model_strongKW f` unfolds to the known-size branch of `composeTW`: `withBoundFixed`
applied to `composeUW (axes_strongK f) familyGoal parts_strongK`, with `teamAt` and
`coloursAt` reindexed by the pair `(w, N)` — the team is `w.1.team` and a colour is read from
`w.1` at the index `a.1 w.2`. This is the same shape as the old `model_strongK f`
(`composeT`'s `withBoundFixed` branch), with only the wake-run readings of `composeUW`
changed. Proved by `rfl`. -/
theorem model_strongKW_eq (f : ℕ) :
    model_strongKW f =
      { withBoundFixed (composeUW (axes_strongK f) familyGoal parts_strongK) with
        teamAt := fun _ w => w.1.team
        coloursAt := fun a w =>
          (composeUW (axes_strongK f) familyGoal parts_strongK).coloursAt (a.1 w.2) w.1 } := rfl

/-! ## The assumptions are the old ones -/

/-- The wake-run model `model_weakUW f` has the same assumptions as the old model
`model_weakU f`: passing from `composeT` to `composeTW` changes only the runs, not the
assumptions read from the axes and goal. Proved by `rfl`, so assumption facts proved for the
old family apply to the wake-run family unchanged. -/
theorem model_weakUW_assumptions (f : ℕ) :
    (model_weakUW f).assumptions = (model_weakU f).assumptions := rfl

/-- The wake-run model `model_weakKW f` has the same assumptions as the old model
`model_weakK f`: passing from `composeT` to `composeTW` changes only the runs, not the
assumptions read from the axes and goal. Proved by `rfl`, so assumption facts proved for the
old family apply to the wake-run family unchanged. -/
theorem model_weakKW_assumptions (f : ℕ) :
    (model_weakKW f).assumptions = (model_weakK f).assumptions := rfl

/-- The wake-run model `model_strongUW f` has the same assumptions as the old model
`model_strongU f`: passing from `composeT` to `composeTW` changes only the runs, not the
assumptions read from the axes and goal. Proved by `rfl`, so assumption facts proved for the
old family apply to the wake-run family unchanged. -/
theorem model_strongUW_assumptions (f : ℕ) :
    (model_strongUW f).assumptions = (model_strongU f).assumptions := rfl

/-- The wake-run model `model_strongKW f` has the same assumptions as the old model
`model_strongK f`: passing from `composeT` to `composeTW` changes only the runs, not the
assumptions read from the axes and goal. Proved by `rfl`, so assumption facts proved for the
old family apply to the wake-run family unchanged. -/
theorem model_strongKW_assumptions (f : ℕ) :
    (model_strongKW f).assumptions = (model_strongK f).assumptions := rfl

/-! ## `admits` is the old one -/

/-- The wake-run model `model_weakUW f` admits exactly the same algorithms on the same instances as the old model `model_weakU f`: for every budget `f`, algorithm `u` and instance `w` of the old model, `(model_weakUW f).admits u w` holds if and only if `(model_weakU f).admits u w` holds. Passing from `composeT` to `composeTW` changes only the runs, not admissibility. Proved by `Iff.rfl`. -/
theorem model_weakUW_admits (f : ℕ) (u : (model_weakU f).Algo) (w : (model_weakU f).World) :
    (model_weakUW f).admits u w ↔ (model_weakU f).admits u w := Iff.rfl

/-- The wake-run model `model_weakKW f` admits exactly the same algorithms on the same instances as the old model `model_weakK f`: for every budget `f`, algorithm `u` and instance `w` of the old model, `(model_weakKW f).admits u w` holds if and only if `(model_weakK f).admits u w` holds. Passing from `composeT` to `composeTW` changes only the runs, not admissibility. Proved by `Iff.rfl`. -/
theorem model_weakKW_admits (f : ℕ) (u : (model_weakK f).Algo) (w : (model_weakK f).World) :
    (model_weakKW f).admits u w ↔ (model_weakK f).admits u w := Iff.rfl

/-- The wake-run model `model_strongUW f` admits exactly the same algorithms on the same instances as the old model `model_strongU f`: for every budget `f`, algorithm `u` and instance `w` of the old model, `(model_strongUW f).admits u w` holds if and only if `(model_strongU f).admits u w` holds. Passing from `composeT` to `composeTW` changes only the runs, not admissibility. Proved by `Iff.rfl`. -/
theorem model_strongUW_admits (f : ℕ) (u : (model_strongU f).Algo)
    (w : (model_strongU f).World) :
    (model_strongUW f).admits u w ↔ (model_strongU f).admits u w := Iff.rfl

/-- The wake-run model `model_strongKW f` admits exactly the same algorithms on the same instances as the old model `model_strongK f`: for every budget `f`, algorithm `u` and instance `w` of the old model, `(model_strongKW f).admits u w` holds if and only if `(model_strongK f).admits u w` holds. Passing from `composeT` to `composeTW` changes only the runs, not admissibility. Proved by `Iff.rfl`. -/
theorem model_strongKW_admits (f : ℕ) (u : (model_strongK f).Algo)
    (w : (model_strongK f).World) :
    (model_strongKW f).admits u w ↔ (model_strongK f).admits u w := Iff.rfl

/-! ## The parts are synchronous, the goal is not live, the starts are distinct -/

/-- The timing predicate of `parts_weakU` is full synchrony: for every index type `ι` and schedule `σ : RoundSchedule ι`, if `parts_weakU.timing.predicate σ` holds then `σ` is `IsFSync`, i.e. every agent is active in every round. The hypothesis is exactly the parts' timing condition and the conclusion is the same condition unfolded, so the proof is the identity function. -/
theorem parts_weakU_sync {ι : Type} (σ : RoundSchedule ι) :
    parts_weakU.timing.predicate σ → IsFSync σ := id

/-- The timing predicate of `parts_strongU` is full synchrony: for every index type `ι` and schedule `σ : RoundSchedule ι`, if `parts_strongU.timing.predicate σ` holds then `σ` is `IsFSync`, i.e. every agent is active in every round. The hypothesis is exactly the parts' timing condition and the conclusion is the same condition unfolded, so the proof is the identity function. -/
theorem parts_strongU_sync {ι : Type} (σ : RoundSchedule ι) :
    parts_strongU.timing.predicate σ → IsFSync σ := id

/-- The timing predicate of `parts_weakK` is full synchrony: for every index type `ι` and schedule `σ : RoundSchedule ι`, if `parts_weakK.timing.predicate σ` holds then `σ` is `IsFSync`, i.e. every agent is active in every round. The hypothesis is exactly the parts' timing condition and the conclusion is the same condition unfolded, so the proof is the identity function. -/
theorem parts_weakK_sync {ι : Type} (σ : RoundSchedule ι) :
    parts_weakK.timing.predicate σ → IsFSync σ := id

/-- The timing predicate of `parts_strongK` is full synchrony: for every index type `ι` and schedule `σ : RoundSchedule ι`, if `parts_strongK.timing.predicate σ` holds then `σ` is `IsFSync`, i.e. every agent is active in every round. The hypothesis is exactly the parts' timing condition and the conclusion is the same condition unfolded, so the proof is the identity function. -/
theorem parts_strongK_sync {ι : Type} (σ : RoundSchedule ι) :
    parts_strongK.timing.predicate σ → IsFSync σ := id

/-- The goal of `parts_weakU` is not live: its `live` flag is `false`. The goal is the shared `familyGoal` (the gathering goal), which imposes no liveness requirement, so the goal's `live` field is the literal `false`. Proved by `rfl`. -/
theorem parts_weakU_live : parts_weakU.goal.live = false := rfl
/-- The goal of `parts_strongU` is not live: its `live` flag is `false`. The goal is the shared `familyGoal` (the gathering goal), which imposes no liveness requirement, so the goal's `live` field is the literal `false`. Proved by `rfl`. -/
theorem parts_strongU_live : parts_strongU.goal.live = false := rfl
/-- The goal of `parts_weakK` is not live: its `live` flag is `false`. The goal is the shared `familyGoal` (the gathering goal), which imposes no liveness requirement, so the goal's `live` field is the literal `false`. Proved by `rfl`. -/
theorem parts_weakK_live : parts_weakK.goal.live = false := rfl
/-- The goal of `parts_strongK` is not live: its `live` flag is `false`. The goal is the shared `familyGoal` (the gathering goal), which imposes no liveness requirement, so the goal's `live` field is the literal `false`. Proved by `rfl`. -/
theorem parts_strongK_live : parts_strongK.goal.live = false := rfl

/-- **The starts are distinct** on every admitted instance (initial `dispersed`), so `WokenByVisit`
wakes no agent in round `0` (`Compose.not_colocated_zero`): the coordinator's condition of
9 Dec 2026. -/
theorem weak_start_injective (f : ℕ) (w : GraphAgentInstance)
    (hok : parts_weakU.instanceOk (axes_weakU f) w) : Function.Injective w.start := by
  obtain ⟨-, -, -, -, hd, -⟩ := hok
  exact hd

theorem strong_start_injective (f : ℕ) (w : GraphAgentInstance)
    (hok : parts_strongU.instanceOk (axes_strongU f) w) : Function.Injective w.start := by
  obtain ⟨-, -, -, -, hd, -⟩ := hok
  exact hd

/-! ## F3 at the family level -/

/-- A claim over wake runs is a claim of the old family (no weakening: the new claim is the
stronger one). -/
theorem FwU_goodClaimOn_of_W {k : ℕ → ℕ} (h : GoodClaimOn FwUW k) : GoodClaimOn FwU k :=
  fun f hf => claimTOn_composeU_of_composeUW parts_weakU (axes_weakU f) familyGoal false
    parts_weakU_sync parts_weakU_live _ _ (h f hf)

theorem FsU_goodClaimOn_of_W {k : ℕ → ℕ} (h : GoodClaimOn FsUW k) : GoodClaimOn FsU k :=
  fun f hf => claimTOn_composeU_of_composeUW parts_strongU (axes_strongU f) familyGoal false
    parts_strongU_sync parts_strongU_live _ _ (h f hf)

theorem FwK_goodClaimOn_of_W {k : ℕ → ℕ} (h : GoodClaimOn FwKW k) : GoodClaimOn FwK k :=
  fun f hf => claimTOn_bound_of_W parts_weakK (axes_weakK f) familyGoal false
    parts_weakK_sync parts_weakK_live _ _ (h f hf)

theorem FsK_goodClaimOn_of_W {k : ℕ → ℕ} (h : GoodClaimOn FsKW k) : GoodClaimOn FsK k :=
  fun f hf => claimTOn_bound_of_W parts_strongK (axes_strongK f) familyGoal false
    parts_strongK_sync parts_strongK_live _ _ (h f hf)

/-- An impossibility of the old family holds over wake runs. -/
theorem FwUW_goodQuestionOnFrom {f₀ : ℕ} {k : ℕ → ℕ} (h : GoodQuestionOnFrom FwU f₀ k) :
    GoodQuestionOnFrom FwUW f₀ k :=
  fun f hf => questionOnT_composeUW_of_composeU parts_weakU (axes_weakU f) familyGoal false
    parts_weakU_sync parts_weakU_live _ _ (h f hf)

theorem FsUW_goodQuestionOnFrom {f₀ : ℕ} {k : ℕ → ℕ} (h : GoodQuestionOnFrom FsU f₀ k) :
    GoodQuestionOnFrom FsUW f₀ k :=
  fun f hf => questionOnT_composeUW_of_composeU parts_strongU (axes_strongU f) familyGoal false
    parts_strongU_sync parts_strongU_live _ _ (h f hf)

theorem FwKW_goodQuestionOnFrom {f₀ : ℕ} {k : ℕ → ℕ} (h : GoodQuestionOnFrom FwK f₀ k) :
    GoodQuestionOnFrom FwKW f₀ k :=
  fun f hf => questionOnT_bound_W_of_old parts_weakK (axes_weakK f) familyGoal false
    parts_weakK_sync parts_weakK_live _ _ (h f hf)

theorem FsKW_goodQuestionOnFrom {f₀ : ℕ} {k : ℕ → ℕ} (h : GoodQuestionOnFrom FsK f₀ k) :
    GoodQuestionOnFrom FsKW f₀ k :=
  fun f hf => questionOnT_bound_W_of_old parts_strongK (axes_strongK f) familyGoal false
    parts_strongK_sync parts_strongK_live _ _ (h f hf)

theorem FwUW_goodQuestionOn {k : ℕ → ℕ} (h : GoodQuestionOn FwU k) : GoodQuestionOn FwUW k :=
  FwUW_goodQuestionOnFrom h

theorem FsUW_goodQuestionOn {k : ℕ → ℕ} (h : GoodQuestionOn FsU k) : GoodQuestionOn FsUW k :=
  FsUW_goodQuestionOnFrom h

theorem FwKW_goodQuestionOn {k : ℕ → ℕ} (h : GoodQuestionOn FwK k) : GoodQuestionOn FwKW k :=
  FwKW_goodQuestionOnFrom h

theorem FsKW_goodQuestionOn {k : ℕ → ℕ} (h : GoodQuestionOn FsK k) : GoodQuestionOn FsKW k :=
  FsKW_goodQuestionOnFrom h

/-! ## Non-vacuity: the classes are inhabited (admission does not read the runs) -/

theorem FwUW_inhabited (f k : ℕ) (hk : 1 ≤ k) :
    QuestionOnT.Inhabited (FwUW.model f) (FwUW.ExactClass f k) .finite :=
  FwU_inhabited f k hk

theorem FwKW_inhabited (f k : ℕ) (hk : 1 ≤ k) :
    QuestionOnT.Inhabited (FwKW.model f) (FwKW.ExactClass f k) .finite :=
  FwK_inhabited f k hk

theorem FsUW_inhabited (f k : ℕ) (hk : 1 ≤ k) :
    QuestionOnT.Inhabited (FsUW.model f) (FsUW.ExactClass f k) .finite :=
  FsU_inhabited f k hk

theorem FsKW_inhabited (f k : ℕ) (hk : 1 ≤ k) :
    QuestionOnT.Inhabited (FsKW.model f) (FsKW.ExactClass f k) .finite :=
  FsK_inhabited f k hk

/-- The classes of the claim halves are inhabited too (at least `k` good agents). -/
theorem FwUW_atLeast_inhabited (f k : ℕ) (hk : 1 ≤ k) :
    QuestionOnT.Inhabited (FwUW.model f) (FwUW.AtLeastClass f k) .finite := by
  obtain ⟨alg, C, w, hw, hg, ht, hs⟩ := FwUW_inhabited f k hk
  exact ⟨alg, C, w, hw, hg.ge, ht, hs⟩

theorem FwKW_atLeast_inhabited (f k : ℕ) (hk : 1 ≤ k) :
    QuestionOnT.Inhabited (FwKW.model f) (FwKW.AtLeastClass f k) .finite := by
  obtain ⟨alg, C, w, hw, hg, ht, hs⟩ := FwKW_inhabited f k hk
  exact ⟨alg, C, w, hw, hg.ge, ht, hs⟩

theorem FsUW_atLeast_inhabited (f k : ℕ) (hk : 1 ≤ k) :
    QuestionOnT.Inhabited (FsUW.model f) (FsUW.AtLeastClass f k) .finite := by
  obtain ⟨alg, C, w, hw, hg, ht, hs⟩ := FsUW_inhabited f k hk
  exact ⟨alg, C, w, hw, hg.ge, ht, hs⟩

theorem FsKW_atLeast_inhabited (f k : ℕ) (hk : 1 ≤ k) :
    QuestionOnT.Inhabited (FsKW.model f) (FsKW.AtLeastClass f k) .finite := by
  obtain ⟨alg, C, w, hw, hg, ht, hs⟩ := FsKW_inhabited f k hk
  exact ⟨alg, C, w, hw, hg.ge, ht, hs⟩

theorem FwUW_goodInhabited_succ : GoodInhabited FwUW (fun f => f + 1) :=
  fun f _ => FwUW_inhabited f (f + 1) (Nat.le_add_left _ _)

theorem FsKW_goodInhabited_self : GoodInhabited FsKW (fun f => f) :=
  fun f hf => FsKW_inhabited f f hf

theorem FsUW_goodInhabited_succ : GoodInhabited FsUW (fun f => f + 1) :=
  fun f _ => FsUW_inhabited f (f + 1) (Nat.le_add_left _ _)

/-! ## D3: the bodies of the two optimality rows at the wake families -/

/-- **The weakly Byzantine optimality body over wake runs gives only the two claim halves of
the old body**: `GoodClaimOn FwU (fun f => f + 2)` and `GoodClaimOn FwK (fun _ => 1)`. It does
not give the old body: the lower half `GoodQuestionOn FwU (fun f => f + 1)` is false at `f = 1`
(`FaultBudget/WeakLower.lean`, `not_goodQuestionOn_FwU`), so the row moved to `(FwUW, FwKW)`
is not the old body without that lower half. -/
theorem optimal_team_weak_byzantine_W_imp :
    ((GoodQuestionOn FwUW (fun f => f + 1) ∧ GoodClaimOn FwUW (fun f => f + 2)) ∧
        GoodClaimOn FwKW (fun _ => 1)) →
      GoodClaimOn FwU (fun f => f + 2) ∧ GoodClaimOn FwK (fun _ => 1) :=
  fun ⟨⟨_, hU⟩, hK⟩ => ⟨FwU_goodClaimOn_of_W hU, FwK_goodClaimOn_of_W hK⟩

/-- **The lower half of the weakly Byzantine row over wake runs follows from the old one.** Its
hypothesis `GoodQuestionOn FwU (fun f => f + 1)` is false at `f = 1`
(`FaultBudget/WeakLower.lean`, `not_goodQuestionOn_FwU`), so this implication is vacuous;
`GoodQuestionOn FwUW (fun f => f + 1)` is NOT SETTLED. -/
theorem optimal_team_weak_byzantine_W_lower (h : GoodQuestionOn FwU (fun f => f + 1)) :
    GoodQuestionOn FwUW (fun f => f + 1) :=
  FwUW_goodQuestionOn h

/-- **The strongly Byzantine optimality body over wake runs implies the old claim halves.** -/
theorem optimal_team_byzantine_W_imp :
    ((GoodQuestionOnFrom FsKW 2 (fun f => f) ∧ GoodClaimOn FsKW (fun f => f + 1)) ∧
        (GoodQuestionOn FsUW (fun f => f + 1) ∧ GoodClaimOn FsUW (fun f => f + 2))) →
      GoodClaimOn FsK (fun f => f + 1) ∧ GoodClaimOn FsU (fun f => f + 2) :=
  fun ⟨⟨_, hK⟩, ⟨_, hU⟩⟩ => ⟨FsK_goodClaimOn_of_W hK, FsU_goodClaimOn_of_W hU⟩

/-- **The lower halves of the strongly Byzantine row over wake runs follow from the old ones.**
Conditional on `GoodQuestionOnFrom FsK 2 (fun f => f)` (PROVED in `FaultBudget/StrongLower.lean`)
and on `GoodQuestionOn FsU (fun f => f + 1)` (NOT SETTLED without the stop). -/
theorem optimal_team_byzantine_W_lower (hK : GoodQuestionOnFrom FsK 2 (fun f => f))
    (hU : GoodQuestionOn FsU (fun f => f + 1)) :
    GoodQuestionOnFrom FsKW 2 (fun f => f) ∧ GoodQuestionOn FsUW (fun f => f + 1) :=
  ⟨FsKW_goodQuestionOnFrom hK, FsUW_goodQuestionOn hU⟩

end MobilityMatters.Survey.GatheringGraphs.FaultBudgetWakeModels
