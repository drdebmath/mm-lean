module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The fault budget as a parameter: families of models indexed by `f` (task #54, 16 Nov 2026)

NOT GENERATED. An additive shape file (APPROVAL #54, D1): nothing in `Framework/Core.lean`, in
`TeamFromInstance/Core.lean` or in `Model` changes.

The Byzantine-gathering results of [Dieudonne2014Mischief] and [Bouchard2016Byzantine] are stated
**for every fault budget `f`**, with `f` known to all agents (Dieudonne2014Mischief p.1:3: "The
parameter f is known to all agents"; Bouchard2016Byzantine §1.2: "The parameter f is known to all
agents"), and they count the **good** agents, not the team: "f-Byzantine gathering of k good
agents". A single `Model` fixes the budget (its axes carry `crashes`) and measures the team, so the
statements need

* a **family of models** `f ↦ model f`, one per budget (`FaultFamily.model`);
* the **number of good agents** of an instance (`FaultFamily.good`);
* the instances the family is meant on (`FaultFamily.toldSize`): with a known size the agents are
  told `n` exactly, with an unknown size this is `True`.

**The shapes.** One algorithm per budget (`∀ f, ∃ alg`) is the reading of "f is known to all
agents". The class of instances is: `k f` good agents (exactly, for an impossibility; at least, for
a claim), every agent that is not good may be Byzantine (`team ≤ good + f`, Dieudonne2014Mischief
p.1:3: the faulty agents are among the team, at most `f` of them; APPROVAL #54, D3), and the told
size. The budget ranges over `1 ≤ f`: `f = 0` is the fault-free variant (APPROVAL #54, change to
D1). The team slot is `finite` (the team is the instance's), and the colours, memory and time are
not constrained.

| Lean | reading | status |
|---|---|---|
| `FaultFamily` | models indexed by the budget, with the good agents and the told size | definition |
| `GoodQuestionOn F k` | for every `f ≥ 1`, no algorithm gathers `k f` good agents on every admitted instance of the class | shape |
| `GoodQuestionOnFrom F f₀ k` | the same for every `f ≥ f₀` (`GoodQuestionOn F k ↔ GoodQuestionOnFrom F 1 k`) | shape |
| `GoodClaimOn F k` | for every `f ≥ 1`, one algorithm gathers every admitted instance with at least `k f` good agents, and covers one | shape |
| `GoodInhabited F k` | for every `f ≥ 1`, the class of `GoodQuestionOn F k` has an admitted instance | non-vacuity witness |
-/

namespace MobilityMatters.Formalization

/-- **A family of models indexed by the fault budget `f`**, with the number of **good** agents of
an instance and the instances the family is meant on (`toldSize`: the agents are told the size of
the instance; `True` when the size is unknown). -/
structure FaultFamily where
  /-- the model with fault budget `f` -/
  model : ℕ → Model
  /-- the number of good agents of an instance -/
  good : ∀ f : ℕ, (model f).World → ℕ
  /-- the instances the family is meant on (the told size; `True` when the size is unknown) -/
  toldSize : ∀ f : ℕ, (model f).World → Prop

namespace FaultFamily

/-- **The class of an impossibility**: exactly `k` good agents, every other agent of the team may
be Byzantine (`team ≤ good + f`), and the told size. -/
def ExactClass (F : FaultFamily) (f k : ℕ) (w : (F.model f).World) : Prop :=
  F.good f w = k ∧ (F.model f).team w ≤ F.good f w + f ∧ F.toldSize f w

/-- **The class of a claim**: at least `k` good agents, every other agent of the team may be
Byzantine (`team ≤ good + f`), and the told size. -/
def AtLeastClass (F : FaultFamily) (f k : ℕ) (w : (F.model f).World) : Prop :=
  k ≤ F.good f w ∧ (F.model f).team w ≤ F.good f w + f ∧ F.toldSize f w

end FaultFamily

/-- **An impossibility on the good agents, for every budget**: for every `f ≥ 1`, no algorithm
(one per `f`: `f` is known) meets the goal on every admitted instance with exactly `k f` good
agents, at most `f` other agents (each of which may be Byzantine) and the told size, among the
algorithms that admit such an instance. -/
def GoodQuestionOn (F : FaultFamily) (k : ℕ → ℕ) : Prop :=
  ∀ f : ℕ, 1 ≤ f →
    QuestionOnT (F.model f) (F.ExactClass f (k f)) .finite .finite .finite .finite

/-- **An impossibility on the good agents, for every budget from `f₀` on**: `GoodQuestionOn` with
the budgets `f ≥ f₀` (FOLLOW-UP #54 of 16 Nov 2026, correction (2)): a result that needs a larger
budget than `1` (Theorem 4.7 of [Dieudonne2014Mischief] is false at `f = 1`: a lone good agent
that never moves and stops in round `0` gathers) is stated from its least budget on. -/
def GoodQuestionOnFrom (F : FaultFamily) (f₀ : ℕ) (k : ℕ → ℕ) : Prop :=
  ∀ f : ℕ, f₀ ≤ f →
    QuestionOnT (F.model f) (F.ExactClass f (k f)) .finite .finite .finite .finite

/-- `GoodQuestionOn` is `GoodQuestionOnFrom` at the budget `1`. -/
theorem goodQuestionOn_iff_from (F : FaultFamily) (k : ℕ → ℕ) :
    GoodQuestionOn F k ↔ GoodQuestionOnFrom F 1 k :=
  Iff.rfl

/-- **A claim on the good agents, for every budget**: for every `f ≥ 1`, one algorithm (it knows
`f`) meets the goal on every admitted instance with at least `k f` good agents, at most `f` other
agents (each of which may be Byzantine) and the told size, and it admits such an instance. -/
def GoodClaimOn (F : FaultFamily) (k : ℕ → ℕ) : Prop :=
  ∀ f : ℕ, 1 ≤ f →
    ClaimTOn (F.model f) (F.AtLeastClass f (k f)) .finite .finite .finite .finite

/-- **The class of `GoodQuestionOn F k` is inhabited for every budget**: the non-vacuity witness
of the impossibility shape (`QuestionOnT.of_not_inhabited`: an empty class makes it true for no
reason). -/
def GoodInhabited (F : FaultFamily) (k : ℕ → ℕ) : Prop :=
  ∀ f : ℕ, 1 ≤ f → QuestionOnT.Inhabited (F.model f) (F.ExactClass f (k f)) .finite

/-- **A claim restricts to the exact class** whenever that class has a covered instance: the
algorithm of `GoodClaimOn F k` meets the goal on the instances with exactly `k f` good agents. -/
theorem GoodClaimOn.meets_exact {F : FaultFamily} {k : ℕ → ℕ} {f : ℕ} (hf : 1 ≤ f)
    (h : GoodClaimOn F k) :
    ∃ alg : (F.model f).Algo, ∃ C : ℕ,
      ∀ w, Covers (F.model f) .finite C alg w → F.ExactClass f (k f) w →
        (F.model f).Solves alg w := by
  obtain ⟨alg, C, -, -, -, -, hs⟩ := h f hf
  refine ⟨alg, C, fun w hw hcl => hs w ⟨hw, ?_⟩⟩
  obtain ⟨hg, ht, hs'⟩ := hcl
  exact ⟨hg.ge, ht, hs'⟩

end MobilityMatters.Formalization
