module

public import MobilityMatters.Assemble.BlackHole
public import MobilityMatters.Formalization.TeamFromInstance.Programs

@[expose] public section

/-!
# Black hole search with tokens: the token-budget measure (hub task #87)

The engine `Assemble/BlackHole.lean` fixes the tokens of an algorithm: each of its `team`
agents starts with `tokensOf` tokens (`KnownAlgo.tokens`, `SodAlgo.tokens`, `MapAlgo.tokens`),
and `tokenCount`/`tokenCarry` conserve them.  This additive module names the **token load** of
an algorithm, the total number of tokens in the system at the start,

  `tokenLoad axes alg = team axes alg * tokensOf … alg`,

which is the parameter `t` of [Balamohan2016Tokens] (§2.1, p. 171: `t` identical tokens, all
at the home base).  The model gives each agent its `τ` tokens instead of putting the `t`
tokens on the home base; every agent starts at the home base and may drop its tokens there in
its first action, so for a lower bound this only regroups the same `t` tokens at the same
node.  An algorithm is chosen per degree class, so its load does not depend on `n` or `Δ`:
the measure is per algorithm, not per instance.

`Model.WithTokenLoad` is a model with that measure on its algorithms (no default, like
`Model.WithNat` of task #52, but on algorithms); `assembleWithTokens` is the engine's model
with the load, and `(assembleWithTokens axes goal).toModel = assemble axes goal` holds by
`rfl`, so every existing row over `model_tokens` is unchanged.

## The rows of the variant `tokens` (Step-1 contract, approved 8 Dec 2026)

| source | Lean name | status |
|---|---|---|
| [Dobrev2013Tokens] (Δ+1 agents, O(Δ²) tokens) | `obligation_Dobrev2013Tokens_tokens_0` | byte-identical; CONDITIONAL (#840) |
| [Balamohan2016Tokens] Thm 4 (Δ+2 agents, O(mn)) | `obligation_Balamohan2016Tokens_tokens_1` | byte-identical; weaker than the paper (3 tokens not asserted), not defective (#840) |
| [Balamohan2016Tokens] Thm 1, pp. 173–174; §1.2 p. 170 ("if t = O(1), then Δ+1 agents are not sufficient") | `obligation_lb_Balamohan2016Tokens_tokens_0` | RESTATED over `Model.WithTokenLoad` with the budget (shape `TokenBudgetLB` below); STATED |
| [Balamohan2016Tokens] Thm 3 (Ω(n²/Δ) time for (2−ε)Δ agents) | `obligation_lb_Balamohan2016Tokens_tokens_1` | byte-identical (token-independent bound) |
| optimality `agents` (Δ+2 with O(1) tokens) | — | NOT STATED (withdrawn by #86; follow-up task: lower half = corrected R3, upper half with `tokenLoad ≤ c`) |
| optimality `time` (gap) | — | no proposition |
| [Balamohan2016Tokens] Thm 2 ("2 tokens never suffice", p. 174) | — | NOT STATED: Thm 2 assumes anonymous agents, the model gives agents indices (`Protocol.init`) |

Fidelity risks of the restated row (to be checked by its proof): (i) the model's agents have
indices (`Protocol.init`), Thm 1 assumes anonymous agents; (ii) the goal is the covering walk,
weaker than locating the black hole, so the row is stronger than the paper, but Thm 1's
adversary sends every agent into the black hole, so the covering walk fails too; (iii) the
agents know `n` only, not `m`, which only weakens them.

## Results

* `tokenLoad`, `Model.WithTokenLoad`, `assembleWithTokens`, `assembleWithTokens_toModel`.
* `tokenLoad_known`: with knowledge `none`, the load is `k * tokens`.
* `stopAlgo`, `tokenLoad_stopAlgo`, `lt_tokenLoad_stopAlgo`: the sanity witness, a concrete
  algorithm of `d + 1` agents with one token each, of load `d + 1`, above every `c ≤ d`.
* `not_tokenLoad_le_of_team`: an algorithm whose agents carry a token and whose team exceeds
  `c` is outside the budget class `tokenLoad ≤ c`; so the solvers of
  `obligation_Dobrev2013Tokens_tokens_0` (Δ+1 agents with tokens) do not refute the restated
  row the way `tokens840_rows_inconsistent` (#840) refuted the old one.
* `TokenBudgetLB`: the shape of the restated row.  `tokenBudgetToy_consistent`: on a model
  with instances, the shape of `obligation_Dobrev2013Tokens_tokens_0`, `TokenBudgetLB` and
  `load ≥ team` hold together, while the old unbudgeted row fails: the corrected rows do not
  force `IsEmpty World`.
-/

namespace MobilityMatters.Formalization

/-- **A model with a token load on its algorithms** (hub task #87): the model `toModel` and the
number `tokenLoad alg` of tokens the algorithm `alg` puts into the system at the start (the
parameter `t` of [Balamohan2016Tokens]).  The field has no default. -/
structure Model.WithTokenLoad extends Model where
  /-- the total number of tokens of the algorithm at the start -/
  tokenLoad : Algo → ℕ

end MobilityMatters.Formalization

namespace MobilityMatters.Assemble.BlackHole

open MobilityMatters.Formalization MobilityMatters.Papers.BlackHoleModel

/-- **The token load of an algorithm**: its team times the tokens of each agent, the total
number of tokens in the system at the start. -/
def tokenLoad (axes : BlackHoleAxes) (alg : Algo axes) : ℕ :=
  team axes alg * tokensOf axes.knowledge axes.topology axes.timing alg

/-- **The model of a variant with its token load.** -/
noncomputable def assembleWithTokens (axes : BlackHoleAxes) (goal : BlackHoleGoal) :
    Model.WithTokenLoad where
  toModel := assemble axes goal
  tokenLoad := tokenLoad axes

/-- The model under the load is the engine's model. -/
theorem assembleWithTokens_toModel (axes : BlackHoleAxes) (goal : BlackHoleGoal) :
    (assembleWithTokens axes goal).toModel = assemble axes goal := rfl

/-- The load of the assembled model is `tokenLoad`. -/
theorem assembleWithTokens_tokenLoad (axes : BlackHoleAxes) (goal : BlackHoleGoal)
    (alg : Algo axes) : (assembleWithTokens axes goal).tokenLoad alg = tokenLoad axes alg := rfl

/-- With knowledge `none` (the variant `tokens`), the load is `k * tokens`. -/
theorem tokenLoad_known (axes : BlackHoleAxes) (alg : KnownAlgo axes.timing) :
    tokenLoad { axes with knowledge := .none } alg = alg.k * alg.tokens := rfl

/-- **An algorithm whose agents carry a token and whose team exceeds `c` has load above `c`.** -/
theorem not_tokenLoad_le_of_team (axes : BlackHoleAxes) (alg : Algo axes) (c : ℕ)
    (hτ : 1 ≤ tokensOf axes.knowledge axes.topology axes.timing alg)
    (hk : c < team axes alg) : ¬ tokenLoad axes alg ≤ c := by
  intro h
  have h2 : team axes alg * 1 ≤ team axes alg * tokensOf axes.knowledge axes.topology
      axes.timing alg := Nat.mul_le_mul_left _ hτ
  rw [Nat.mul_one] at h2
  exact absurd (lt_of_lt_of_le hk (h2.trans h)) (lt_irrefl _)

/-- The protocol that stops at once, reporting the empty path. -/
def stopProto (D : ℕ) : ProtoT .async D :=
  (show Protocol ℕ ℕ D from
    { init := fun _ => 0, board0 := 0, act := fun s _ => (s, 0, Action.stop []) })

/-- **The sanity witness**: a concrete algorithm of `d + 1` agents with one token each. -/
def stopAlgo (d : ℕ) : KnownAlgo .async where
  P := fun _ D => stopProto D
  k := d + 1
  tokens := 1

/-- Its load is `d + 1`, at every axes with knowledge `none` and asynchronous timing. -/
theorem tokenLoad_stopAlgo (axes : BlackHoleAxes) (d : ℕ) :
    tokenLoad { axes with knowledge := .none, timing := .async } (stopAlgo d) = d + 1 := by
  show (d + 1) * 1 = d + 1
  rw [Nat.mul_one]

/-- Its load exceeds every `c ≤ d`: an algorithm of `Δ + 1` agents with tokens leaves the
budget class `tokenLoad ≤ c` once `Δ ≥ c`. -/
theorem lt_tokenLoad_stopAlgo (axes : BlackHoleAxes) {c d : ℕ} (h : c ≤ d) :
    c < tokenLoad { axes with knowledge := .none, timing := .async } (stopAlgo d) := by
  rw [tokenLoad_stopAlgo]
  exact Nat.lt_succ_of_le h

/-- **The shape of the restated row** `obligation_lb_Balamohan2016Tokens_tokens_0`
([Balamohan2016Tokens] Thm 1, pp. 173–174; §1.2 p. 170): for every constant `c`, for every
large enough `Δ`, no algorithm of token load at most `c` solves every admitted instance of
maximum degree at most `Δ` with `Δ + 1` agents.  The order `∀ c ∃ d₀` is "t = O(1)". -/
def TokenBudgetLB (M : Model.WithTokenLoad) : Prop :=
  ∀ c : ℕ, ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    QuestionOn (M.toModel.onPrograms (fun alg => M.tokenLoad alg ≤ c))
      (fun w => M.degree w ≤ d) (Bound.atMost (fun _ => d + 1)) Bound.finite Bound.finite
      Bound.finite

/-- A toy model with a token load: the instance `w` has maximum degree `w`, the algorithm `a`
has `a` agents carrying one token each, and solves the instances of degree below `a`. -/
def tokenBudgetToy : Model.WithTokenLoad where
  assumptions := []
  World := ℕ
  Algo := ℕ
  goal a w := w + 1 ≤ a
  Solves a w := w + 1 ≤ a
  team _ := 0
  size w := w + 1
  edges _ := 0
  degree w := w
  agents a := a
  colours _ := 0
  bits _ _ := 0
  time _ _ := 0
  tokenLoad a := a

/-- **The corrected rows do not force `IsEmpty World`** (the non-clash lemma of the approved
contract): on the toy model, which has instances and whose solvers carry at least one token
per agent, the shape of `obligation_Dobrev2013Tokens_tokens_0` and `TokenBudgetLB` both hold,
while the old unbudgeted row (`∃ d₀, ∀ d ≥ d₀, QuestionOn M …`) fails, as #840 showed. -/
theorem tokenBudgetToy_consistent :
    Nonempty tokenBudgetToy.World ∧
    (∀ alg, tokenBudgetToy.agents alg ≤ tokenBudgetToy.tokenLoad alg) ∧
    (∀ d : ℕ, (∃ w : tokenBudgetToy.World, tokenBudgetToy.degree w ≤ d) →
      ∃ alg : tokenBudgetToy.Algo, tokenBudgetToy.agents alg ≤ (d + 1) ∧
        (∃ w : tokenBudgetToy.World, tokenBudgetToy.admits alg w ∧
          tokenBudgetToy.degree w ≤ d) ∧
        ∀ w : tokenBudgetToy.World, tokenBudgetToy.admits alg w →
          tokenBudgetToy.degree w ≤ d → tokenBudgetToy.Solves alg w) ∧
    TokenBudgetLB tokenBudgetToy ∧
    ¬ (∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → QuestionOn tokenBudgetToy.toModel
        (fun w => tokenBudgetToy.degree w ≤ d) (Bound.atMost (fun _ => d + 1)) Bound.finite
        Bound.finite Bound.finite) := by
  refine ⟨⟨(0 : ℕ)⟩, fun _ => le_refl _, ?_, ?_, ?_⟩
  · intro d _
    refine ⟨(d + 1 : ℕ), le_refl _, ⟨(0 : ℕ), trivial, Nat.zero_le _⟩, ?_⟩
    intro w _ hw
    exact Nat.succ_le_succ hw
  · intro c
    refine ⟨c, fun d hd => ?_⟩
    rintro ⟨⟨(a : ℕ), ha⟩, -, -, -, -, -, hs⟩
    have h3 : d + 1 ≤ a := hs d trivial (le_refl d)
    have h4 : a ≤ c := ha
    omega
  · rintro ⟨d₀, h⟩
    exact h d₀ (le_refl _) ⟨(d₀ + 1 : ℕ), fun _ => le_refl _, trivial, trivial, trivial,
      ⟨(0 : ℕ), trivial, Nat.zero_le _⟩, fun w _ hw => Nat.succ_le_succ hw⟩

end MobilityMatters.Assemble.BlackHole
