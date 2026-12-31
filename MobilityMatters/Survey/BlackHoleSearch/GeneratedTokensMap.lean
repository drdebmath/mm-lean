module

public import MobilityMatters.Survey.BlackHoleSearch.GeneratedTokens
public import MobilityMatters.Papers.BlackHoleTokensMapTwoAgents

@[expose] public section

/-!
# Black hole search, `tokens-map`: two agents, four tokens each, over the generated model

The generated model `Models.model_tokens_map` (asynchronous agents with the map, tokens
instead of whiteboards, simple 2-connected graphs) plays an algorithm's protocol through
`Assemble.BlackHole.tokenize`: a node's whiteboard is its number of tokens (`0` at the
start), each agent starts with `MapAlgo.tokens` tokens, and a write is clamped to the tokens
available.  This file proves the survey's optimality of the number of agents:

| obligation | theorem |
|---|---|
| `optimal_agents_tokens_map`: two agents | `optimal_agents_tokens_map` |

**The upper half** is the two-agent protocol of `Papers/BlackHoleTokensMapTwoAgents.lean`
(`tokProto_solves`), which keeps its counts in the graph as the position of one marker
token per agent, plus a home flag: **four tokens per agent, whatever the graph**
(`tokensMapAlgo.tokens = 4`).  The bridge (`run_tokenize_code`) is a simulation: if every
action of a protocol changes the tokens on its node by exactly the change of a count
`used s ≤ τ` of the tokens its agent has put down, the protocol played with `τ` tokens per
agent runs exactly as the protocol itself, each state `s` carried as
`Nat.pair (τ - used s) (code s)` (the tokens still carried, and the state): no write is ever
clamped.  **The lower half** is `Generated.tokens_map_needs_two` (one agent solves no
instance).

The protocol is not the one of [Flocchini2012PingPong] (one pebble per agent and
`Θ(n log n)` moves); its cost is not bounded here, so the time rows of the variant
(`Flocchini2012PingPong_tokens_map_0`, `optimal_time_tokens_map`, `Θ(n log n)` moves) stay open.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.GeneratedTokensMap

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Papers.BlackHoleModel MobilityMatters.Assemble.BlackHole
open MobilityMatters.Survey.BlackHoleSearch.Models

/-! ## Playing a protocol with enough tokens -/

section Simulation

variable {V : Type*} {D k : ℕ} {S : Type*}

/-- The count of tokens left on the node is the count the protocol asks for, when the agent
carries enough. -/
lemma tokenCount_eq {x w u u' τ : ℕ} (h : w + u = x + u') (hu : u ≤ τ) (hu' : u' ≤ τ) :
    tokenCount x w (τ - u) = w := by
  unfold tokenCount; split_ifs <;> omega

/-- The tokens the agent carries afterwards: `τ` minus the tokens it has put down. -/
lemma tokenCarry_eq {x w u u' τ : ℕ} (h : w + u = x + u') (hu : u ≤ τ) (hu' : u' ≤ τ) :
    tokenCarry x w (τ - u) = τ - u' := by
  unfold tokenCarry; rw [tokenCount_eq h hu hu']; omega

/-- The token game with `τ` tokens per agent, written out (`tokenize .async τ`). -/
def tokP (τ : ℕ) (Q : Protocol ℕ ℕ D) : Protocol ℕ ℕ D :=
  Protocol.mk (fun i => Nat.pair τ (Q.init i)) 0
    (fun s v =>
      let r := Q.act (Nat.unpair s).2 v
      (Nat.pair (tokenCarry v.board r.2.1 (Nat.unpair s).1) r.1,
        tokenCount v.board r.2.1 (Nat.unpair s).1, r.2.2))

/-- `tokP` is the token game. -/
theorem tokenize_eq (τ : ℕ) (Q : Protocol ℕ ℕ D) : tokenize .async (D := D) τ Q = tokP τ Q := rfl

/-- A configuration of the protocol, seen in the token game: the state `s` of an agent is
carried with the tokens `τ - used s` it still holds. -/
def tokCfg (f : S → ℕ) (τ : ℕ) (used : S → ℕ) (c : Config V S ℕ D k) : Config V ℕ ℕ D k :=
  { pos := c.pos, status := c.status, entry := c.entry,
    state := fun i => Nat.pair (τ - used (c.state i)) (f (c.state i)), board := c.board }

/-- **One instant of the token game is one instant of the protocol**, when the acting agent's
write is covered by the tokens it carries (or picks up). -/
theorem step_tokenize_code [DecidableEq V] (Q : Protocol S ℕ D) (f : S → ℕ) (g : ℕ → S)
    (hg : ∀ s, g (f s) = s) (τ : ℕ) (used : S → ℕ) (N : Net V D) (b : V)
    (c : Config V S ℕ D k) (e : Fin k × Bool)
    (hw : ∀ i, c.status i = .here → used (c.state i) ≤ τ ∧
      used (Q.act (c.state i) (viewOf N c i)).1 ≤ τ ∧
      (Q.act (c.state i) (viewOf N c i)).2.1 + used (c.state i) =
        c.board (c.pos i) + used (Q.act (c.state i) (viewOf N c i)).1) :
    step N b (tokP τ (Papers.BlackHoleRingTwoAgents.codeProtocol Q f g id id))
        (tokCfg f τ used c) e = tokCfg f τ used (step N b Q c e) := by
  obtain ⟨i, x⟩ := e
  cases x with
  | false => simp only [step_false]
  | true =>
    cases hs : c.status i with
    | here =>
      rw [step_here _ _ _ _ i (show (tokCfg f τ used c).status i = .here from hs),
        step_here _ _ _ _ i hs]
      obtain ⟨hu, hu', heq⟩ := hw i hs
      have hc := tokenCount_eq heq hu hu'
      have hk := tokenCarry_eq heq hu hu'
      simp only [actStep, tokCfg, tokP, Papers.BlackHoleRingTwoAgents.codeProtocol, viewOf,
        Nat.unpair_pair, hg, id] at hc hk ⊢
      rw [hc, hk]
      congr 1
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [Function.update_of_ne hj]
    | transit p =>
      rw [step_transit _ _ _ _ i p (show (tokCfg f τ used c).status i = .transit p from hs),
        step_transit _ _ _ _ i p hs]
      unfold arriveStep
      by_cases hb : N.nbr (c.pos i) p = b
      · simp only [tokCfg, hb, ↓reduceIte]
      · simp only [tokCfg, hb, ↓reduceIte]
    | dead =>
      rw [step_dead _ _ _ _ i (show (tokCfg f τ used c).status i = .dead from hs),
        step_dead _ _ _ _ i hs]
    | done o =>
      rw [step_done _ _ _ _ i o (show (tokCfg f τ used c).status i = .done o from hs),
        step_done _ _ _ _ i o hs]

/-- **The run of the token game is the run of the protocol**, when every action along the
run is covered by the tokens of its agent. -/
theorem run_tokenize_code [DecidableEq V] (Q : Protocol S ℕ D) (f : S → ℕ) (g : ℕ → S)
    (hg : ∀ s, g (f s) = s) (τ : ℕ) (used : S → ℕ) (h0 : Q.board0 = 0)
    (hu0 : ∀ n, used (Q.init n) = 0) (N : Net V D) (b h : V) (σ : ℕ → Fin k × Bool)
    (hw : ∀ t i, (run N b h Q σ t).status i = .here →
      used ((run N b h Q σ t).state i) ≤ τ ∧
      used (Q.act ((run N b h Q σ t).state i) (viewOf N (run N b h Q σ t) i)).1 ≤ τ ∧
      (Q.act ((run N b h Q σ t).state i) (viewOf N (run N b h Q σ t) i)).2.1 +
          used ((run N b h Q σ t).state i) =
        (run N b h Q σ t).board ((run N b h Q σ t).pos i) +
          used (Q.act ((run N b h Q σ t).state i) (viewOf N (run N b h Q σ t) i)).1)
    (t : ℕ) :
    run N b h (tokP τ (Papers.BlackHoleRingTwoAgents.codeProtocol Q f g id id)) σ t =
      tokCfg f τ used (run N b h Q σ t) := by
  induction t with
  | zero =>
    show init _ h = tokCfg f τ used (init Q h)
    simp only [init, tokCfg, tokP, Papers.BlackHoleRingTwoAgents.codeProtocol, hu0,
      Nat.sub_zero, h0]
  | succ t ih =>
    show step N b _ (run N b h _ σ t) (σ t) = tokCfg f τ used (step N b Q (run N b h Q σ t) (σ t))
    rw [ih, step_tokenize_code Q f g hg τ used N b _ (σ t) (hw t)]

end Simulation

/-! ## The algorithm -/

/-- **Two agents with the map and four tokens each**: the token protocol of
`BlackHoleTokensMapTwoAgents` on the st-numbering of the instance. -/
noncomputable def tokensMapAlgo : MapAlgo .arbitrary .async where
  P w := Papers.BlackHoleTokensMapTwoAgents.tokProtoCoded
    (Classical.choice (Papers.BlackHoleStNumbering.stNumbering_exists (w : GraphInst).G
      (w : GraphInst).twoConnected (w : GraphInst).h))
  k := 2
  tokens := 4

/-- **The token protocol with four tokens per agent solves every graph with an st-numbering**
(the papers' model with tokens). -/
theorem solves_tokens {V : Type} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (h b : V)
    (S : Papers.BlackHoleStNumbering.StNumbering G h) (hb : b ≠ h) :
    Solves G h b (tokenize .async (D := D) 4 (Papers.BlackHoleTokensMapTwoAgents.tokProtoCoded S))
      2 := by
  have hs := Papers.BlackHoleTokensMapTwoAgents.tokProto_solves (S := S) hb
  refine ⟨hs.1, fun σ hσ => ?_⟩
  obtain ⟨T, hT⟩ := hs.2 σ hσ
  refine ⟨T, ?_⟩
  rw [tokenize_eq]
  unfold Papers.BlackHoleTokensMapTwoAgents.tokProtoCoded
  rw [run_tokenize_code _ _ _ Papers.BlackHoleTokensMapTwoAgents.decS_encS 4
    (Papers.BlackHoleTokensMapTwoAgents.used S) rfl
    (Papers.BlackHoleTokensMapTwoAgents.used_init S) _ _ _ σ
    (fun t i hs => ⟨Papers.BlackHoleTokensMapTwoAgents.used_le S _,
      Papers.BlackHoleTokensMapTwoAgents.used_le S _,
      Papers.BlackHoleTokensMapTwoAgents.tokProto_used hb σ t i hs⟩)]
  exact hT

/-- **Two agents with four tokens each solve every instance of the generated model.** -/
theorem tokensMapAlgo_solves (w : GraphInst) :
    SolvesAt axes_tokens_map (tokensMapAlgo : Algo axes_tokens_map) w := by
  intro b hb
  have hP : tokensMapAlgo.P w = Papers.BlackHoleTokensMapTwoAgents.tokProtoCoded
      (Classical.choice (Papers.BlackHoleStNumbering.stNumbering_exists w.G w.twoConnected w.h)) := by
    unfold tokensMapAlgo; rfl
  show Solves w.G w.h b (tokenize .async (D := w.D) 4 (tokensMapAlgo.P w)) 2
  rw [hP]
  exact solves_tokens w.G w.h b _ hb

/-- **The survey's optimality of the number of agents for `tokens-map`: two — PROVED in the
generated model.**  Two agents with the map and four tokens each solve every instance
(`tokensMapAlgo_solves`); one agent solves none (`Generated.tokens_map_needs_two`). -/
theorem optimal_agents_tokens_map :
    Claims.black_hole_search.obligation_optimal_agents_tokens_map model_tokens_map
      model_tokens_map_assumptions :=
  ⟨⟨(tokensMapAlgo : Algo axes_tokens_map), le_rfl,
      ⟨Generated.triangleGraphInst, fun h => nomatch h⟩, fun w _ => tokensMapAlgo_solves w⟩,
    fun alg hall => Generated.tokens_map_needs_two alg Generated.triangleGraphInst
      (hall Generated.triangleGraphInst (fun h => nomatch h))⟩

#print axioms run_tokenize_code
#print axioms solves_tokens
#print axioms tokensMapAlgo_solves
#print axioms optimal_agents_tokens_map

end MobilityMatters.Survey.BlackHoleSearch.GeneratedTokensMap
