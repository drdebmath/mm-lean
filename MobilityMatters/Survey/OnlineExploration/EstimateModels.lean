module

public import MobilityMatters.Formalization.Framework.RealQuantity
public import MobilityMatters.Assemble.WeightEstimates
public import MobilityMatters.Formalization.Claims.OnlineExploration.Estimates
public import MobilityMatters.Formalization.Claims.OnlineExploration.EstimatesComplete

@[expose] public section

/-!
# The models of `online-exploration/estimates` and `estimates-complete` with `ϑ` (task #60, step 2a, 16 Nov 2026)

New, additive module (APPROVAL #60, 16 Nov 2026).  There is no generated model of the family
`online-exploration`; these two models are read only by the new statements of task #60 (preview:
`Formalization/Previews/OnlineExploration/Estimates.lean`).  The existing obligations
`obligation_Gehnen2025Graph_estimates_0` and `obligation_Gehnen2025Graph_estimates_complete_0`
are not touched.

Both are built on the engine `Assemble/WeightEstimates.lean` ([Gehnen2025Graph], Definition 2,
PDF p.3): an instance is a GEEWE instance, an algorithm is a deterministic online algorithm that
reads only the revealed weights, it solves an instance when its walk visits every node and ends
at `t`, and the real measure `cost` is the competitive ratio on the instance, travelled weight /
offline optimum.  The real quantity `q` (`Model.WithReal "estimateRatio"`) is `ϑ`, the largest
ratio `u(e)/ℓ(e)` of an announced interval.

* `estimates`: every connected graph, any intervals.
* `estimates-complete`: complete graphs `K_n` (`n ≥ 2`, since `s ≠ t`) with **one uniform interval
  `[ℓ, ϑℓ]`** on every edge, as Theorem 6, Corollary 8 and Theorem 10 require (a wider class would
  overclaim the upper half of the tightness entry).

The natural `time` is the ceiling of the ratio (as in `Assemble/MovingTarget.lean`); `bits` and
`colours` are `0` (the paper's agent has unbounded memory, p.2: no memory row is stated on these
models); `team` and `agents` are `1`.

| declaration | meaning | status |
|---|---|---|
| `model_estimates_vartheta` | `estimates`, `q = ϑ` | DEFINED |
| `model_estimates_complete_vartheta` | `estimates-complete`, `q = ϑ` | DEFINED |
| `model_estimates_vartheta_assumptions`, `model_estimates_complete_vartheta_assumptions` | assumptions are the variant's | PROVED (`rfl`) |
| `model_estimates_vartheta_cost`, `…_q`, `model_estimates_complete_vartheta_uniform` | cost is the ratio, `q` is `ϑ`, uniform `[ℓ, ϑℓ]` | PROVED |
| `model_estimates_vartheta_realizes`, `model_estimates_complete_vartheta_realizes` | non-vacuity: every `ϑ ≥ 1` occurs | PROVED |
| `model_estimates_complete_vartheta_below_two` | non-vacuity: some instance has `ϑ < 2` | PROVED |
| `model_estimates_vartheta_solvable`, `model_estimates_complete_vartheta_solvable` | non-vacuity: some algorithm solves every instance | PROVED |
-/

namespace MobilityMatters.Survey.OnlineExploration

open MobilityMatters.Formalization
open MobilityMatters.Assemble.WeightEstimates

/-- **The model of `online-exploration/estimates` with `ϑ`** (task #60). -/
noncomputable def model_estimates_vartheta : Model.WithReal "estimateRatio" where
  assumptions := Claims.online_exploration.assumptions_estimates
  World := Instance
  Algo := Algorithm
  goal alg w := Solves alg w
  Solves alg w := Solves alg w
  team _ := 1
  size w := w.known.n
  edges w := Nat.card w.known.G.edgeSet
  degree w := ⨆ v, Nat.card (w.known.G.neighborSet v)
  agents _ := 1
  colours _ := 0
  bits _ _ := 0
  time alg w := ⌈ratio alg w⌉₊
  cost alg w := ratio alg w
  q w := w.known.vartheta

/-- **The model of `online-exploration/estimates-complete` with `ϑ`** (task #60). -/
noncomputable def model_estimates_complete_vartheta : Model.WithReal "estimateRatio" where
  assumptions := Claims.online_exploration.assumptions_estimates_complete
  World := { w : Instance // w.known.UniformComplete }
  Algo := Algorithm
  goal alg w := Solves alg w.1
  Solves alg w := Solves alg w.1
  team _ := 1
  size w := w.1.known.n
  edges w := Nat.card w.1.known.G.edgeSet
  degree w := ⨆ v, Nat.card (w.1.known.G.neighborSet v)
  agents _ := 1
  colours _ := 0
  bits _ _ := 0
  time alg w := ⌈ratio alg w.1⌉₊
  cost alg w := ratio alg w.1
  q w := w.1.known.vartheta

/-- The assumptions of `model_estimates_vartheta` are exactly the generated assumptions of the variant `online-exploration/estimates`, so this model adds no assumption of its own. -/
theorem model_estimates_vartheta_assumptions :
    model_estimates_vartheta.assumptions = Claims.online_exploration.assumptions_estimates := rfl

/-- The assumptions of `model_estimates_complete_vartheta` are exactly the generated assumptions of the variant `online-exploration/estimates-complete`, so this model adds no assumption of its own. -/
theorem model_estimates_complete_vartheta_assumptions :
    model_estimates_complete_vartheta.assumptions =
      Claims.online_exploration.assumptions_estimates_complete := rfl

/-- In `model_estimates_vartheta` the real cost of an algorithm on an instance is its competitive ratio: the weight it travels divided by the offline optimum `opt`. -/
theorem model_estimates_vartheta_cost (alg : Algorithm) (w : Instance) :
    model_estimates_vartheta.cost alg w = travelled alg w / opt w := rfl

/-- In `model_estimates_vartheta` the real quantity `q` of an instance is `ϑ`, the largest ratio `u(e)/ℓ(e)` of an announced interval of the known graph. -/
theorem model_estimates_vartheta_q (w : Instance) :
    model_estimates_vartheta.q w = w.known.vartheta := rfl

/-- In `model_estimates_complete_vartheta` the real quantity `q` of an instance (a uniform-interval complete-graph instance) is the `ϑ` of its known graph, by the first projection of the subtype. -/
theorem model_estimates_complete_vartheta_q (w : model_estimates_complete_vartheta.World) :
    model_estimates_complete_vartheta.q w = w.1.known.vartheta := rfl

/-- On `estimates-complete` every instance has one uniform interval `[ℓ, ϑℓ]`, `ϑ = q`. -/
theorem model_estimates_complete_vartheta_uniform (w : model_estimates_complete_vartheta.World) :
    w.1.known.G = ⊤ ∧ ∀ e ∈ w.1.known.G.edgeSet,
      w.1.known.hi e = model_estimates_complete_vartheta.q w * w.1.known.lo e := by
  obtain ⟨θ, hθ, hu⟩ := w.2.vartheta
  exact ⟨w.2.1, fun e he => by rw [model_estimates_complete_vartheta_q, hθ]; exact hu e he⟩

/-- **Non-vacuity: every `ϑ ≥ 1` occurs** in `estimates`. -/
theorem model_estimates_vartheta_realizes (θ : ℝ) (hθ : 1 ≤ θ) :
    ∃ w : model_estimates_vartheta.World, model_estimates_vartheta.q w = θ :=
  ⟨pairInstance θ hθ, pairKnown_vartheta θ hθ⟩

/-- **Non-vacuity: every `ϑ ≥ 1` occurs** in `estimates-complete`. -/
theorem model_estimates_complete_vartheta_realizes (θ : ℝ) (hθ : 1 ≤ θ) :
    ∃ w : model_estimates_complete_vartheta.World, model_estimates_complete_vartheta.q w = θ :=
  ⟨⟨pairInstance θ hθ, pairKnown_uniformComplete θ hθ⟩, pairKnown_vartheta θ hθ⟩

/-- **Non-vacuity: `estimates-complete` has an instance with `ϑ < 2`** (the domain of E3). -/
theorem model_estimates_complete_vartheta_below_two :
    ∃ w : model_estimates_complete_vartheta.World, model_estimates_complete_vartheta.q w < 2 := by
  obtain ⟨w, hw⟩ := model_estimates_complete_vartheta_realizes 1 le_rfl
  exact ⟨w, by rw [hw]; norm_num⟩

/-- **Non-vacuity: some algorithm meets the goal on every instance** of `estimates`. -/
theorem model_estimates_vartheta_solvable :
    ∃ alg : model_estimates_vartheta.Algo, ∀ w : model_estimates_vartheta.World,
      model_estimates_vartheta.admits alg w → model_estimates_vartheta.Solves alg w :=
  ⟨precomputed, fun w _ => precomputed_solves w⟩

/-- **Non-vacuity: some algorithm meets the goal on every instance** of `estimates-complete`. -/
theorem model_estimates_complete_vartheta_solvable :
    ∃ alg : model_estimates_complete_vartheta.Algo,
      ∀ w : model_estimates_complete_vartheta.World,
        model_estimates_complete_vartheta.admits alg w →
          model_estimates_complete_vartheta.Solves alg w :=
  ⟨precomputed, fun w _ => precomputed_solves w.1⟩

end MobilityMatters.Survey.OnlineExploration
