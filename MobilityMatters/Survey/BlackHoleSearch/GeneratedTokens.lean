module

public import MobilityMatters.Survey.BlackHoleSearch.Generated

@[expose] public section

/-!
# Black hole search, `tokens-map`: the generated model is not degenerate

The generated model `Models.model_tokens_map` plays an algorithm's protocol with **tokens**
(`Assemble.BlackHole.tokenize`): the whiteboard of a node is the number of tokens lying on it
(`0` at the start), each agent starts with the algorithm's number `MapAlgo.tokens` of tokens,
and a write is clamped to the tokens available (`tokenCount`, `tokenCarry`).

The lower bound (at least two agents) is `Generated.lb_tokens_map`.  This file proves that the
model is **not degenerate** (`tokens_map_nonvacuous`): the two-agent triangle protocol
(`Proofs.triangleAlgo`), which never uses a whiteboard (it writes the constant `0`), played
with no token at all, solves the triangle.  The bridge is a **simulation**
(`run_tokenize_zero`): for a protocol whose whiteboards start at `0` and which only ever
writes `0`, the run of the protocol played with `0` tokens per agent is its own run, with every
state `s` coded as `Nat.pair 0 s` (no agent ever carries a token, no node ever holds one).

## Why the optimality `optimal_agents_tokens_map` is not proved here

`MapAlgo.tokens` is **one number per algorithm**, not per instance, while the protocol may
depend on the instance (the agents have the map).  The two-agent protocol of the library for
graphs with a map (`BlackHoleMapTwoAgents.stProtocolCoded`) stores at the home base a pair of
counts up to the size of the graph; with tokens, a node can hold at most the `2τ` tokens of
the team, so on the graphs with more than about `2τ` nodes this protocol cannot be played with
`τ` tokens per agent, whatever `τ`.  The upper half of `AgentComplexityIs model_tokens_map 2`
needs a protocol whose use of tokens is bounded by a constant on every graph -- the one pebble
per agent of [Flocchini2012PingPong] -- and that algorithm is not formalised in the library
(`Papers/Flocchini2012PingPong.lean` proves only the local metarule step).
-/

namespace MobilityMatters.Survey.BlackHoleSearch.GeneratedTokens

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Papers.BlackHoleModel MobilityMatters.Assemble.BlackHole
open MobilityMatters.Survey.BlackHoleSearch.Models MobilityMatters.Survey.BlackHoleSearch.Generated

/-! ## Playing a protocol that never writes with no token -/

section Simulation

variable {V : Type*} {D k : ℕ}

/-- The token game of a protocol with no token, written out (`tokenize .async 0`). -/
def tok0 (Q : Protocol ℕ ℕ D) : Protocol ℕ ℕ D :=
  Protocol.mk (fun i => Nat.pair 0 (Q.init i)) 0
    (fun s v =>
      let r := Q.act (Nat.unpair s).2 v
      (Nat.pair (tokenCarry v.board r.2.1 (Nat.unpair s).1) r.1,
        tokenCount v.board r.2.1 (Nat.unpair s).1, r.2.2))

/-- `tok0` is the token game with no token. -/
theorem tokenize_zero_eq (Q : Protocol ℕ ℕ D) : tokenize .async (D := D) 0 Q = tok0 Q := rfl

/-- A configuration of the protocol, seen in the token game with no token: every state `s`
is coded as `Nat.pair 0 s` (the agent carries no token); the whiteboards are unchanged. -/
def tokConfig (c : Config V ℕ ℕ D k) : Config V ℕ ℕ D k :=
  Proofs.encConfig (Nat.pair 0) id c

/-- **One instant of the token game with no token is one instant of the protocol**, from a
configuration whose whiteboards are all `0`, for a protocol that writes only `0`. -/
theorem step_tokenize_zero (Q : Protocol ℕ ℕ D) (hQ : ∀ s v, (Q.act s v).2.1 = 0)
    (N : Net V D) (b : V) (c : Config V ℕ ℕ D k) (hc : ∀ x, c.board x = 0)
    (e : Fin k × Bool) :
    step N b (tok0 Q) (tokConfig c) e = tokConfig (step N b Q c e) := by
  obtain ⟨i, x⟩ := e
  cases x with
  | false => simp only [step_false]
  | true =>
    cases hs : c.status i with
    | here =>
      rw [step_here _ _ _ _ i (show (tokConfig c).status i = .here from hs),
        step_here _ _ _ _ i hs]
      have hb := hc (c.pos i)
      have hw := hQ (c.state i) (viewOf N c i)
      simp only [actStep, tokConfig, Proofs.encConfig, tok0, viewOf, Function.comp_apply,
        Function.comp_update, id, Nat.unpair_pair, hb] at hw ⊢
      simp only [hw, tokenCarry, tokenCount, le_refl, ↓reduceIte, Nat.sub_self, min_self,
        add_zero]
    | transit p =>
      rw [step_transit _ _ _ _ i p (show (tokConfig c).status i = .transit p from hs),
        step_transit _ _ _ _ i p hs]
      unfold arriveStep
      by_cases hb : N.nbr (c.pos i) p = b
      · simp only [tokConfig, Proofs.encConfig, hb, ↓reduceIte]
      · simp only [tokConfig, Proofs.encConfig, hb, ↓reduceIte]
    | dead =>
      rw [step_dead _ _ _ _ i (show (tokConfig c).status i = .dead from hs),
        step_dead _ _ _ _ i hs]
    | done o =>
      rw [step_done _ _ _ _ i o (show (tokConfig c).status i = .done o from hs),
        step_done _ _ _ _ i o hs]

/-- The whiteboards of a protocol that starts at `0` and writes only `0` stay `0`. -/
theorem run_board_zero (Q : Protocol ℕ ℕ D) (h0 : Q.board0 = 0)
    (hQ : ∀ s v, (Q.act s v).2.1 = 0) (N : Net V D) (b h : V) (σ : ℕ → Fin k × Bool)
    (t : ℕ) (x : V) : (run N b h Q σ t).board x = 0 := by
  induction t generalizing x with
  | zero => exact h0
  | succ t ih =>
    show (step N b Q (run N b h Q σ t) (σ t)).board x = 0
    obtain ⟨i, y⟩ := σ t
    cases y with
    | false => simpa only [step_false] using ih x
    | true =>
      cases hs : (run N b h Q σ t).status i with
      | here =>
        rw [step_here _ _ _ _ i hs]
        classical
        simp only [actStep]
        rw [Function.update_apply]
        split_ifs
        · exact hQ _ _
        · exact ih x
      | transit p =>
        rw [step_transit _ _ _ _ i p hs]
        unfold arriveStep
        split_ifs <;> exact ih x
      | dead => rw [step_dead _ _ _ _ i hs]; exact ih x
      | done o => rw [step_done _ _ _ _ i o hs]; exact ih x

/-- **The run of the token game with no token is the run of the protocol**, for a protocol
that starts at `0` and writes only `0`. -/
theorem run_tokenize_zero (Q : Protocol ℕ ℕ D) (h0 : Q.board0 = 0)
    (hQ : ∀ s v, (Q.act s v).2.1 = 0) (N : Net V D) (b h : V) (σ : ℕ → Fin k × Bool)
    (t : ℕ) : run N b h (tok0 Q) σ t = tokConfig (run N b h Q σ t) := by
  induction t with
  | zero =>
    show init (tok0 Q) h = tokConfig (init Q h)
    simp only [init, tokConfig, Proofs.encConfig, tok0, h0]
    rfl
  | succ t ih =>
    show step N b _ (run N b h (tok0 Q) σ t) (σ t) =
      tokConfig (step N b Q (run N b h Q σ t) (σ t))
    rw [ih, step_tokenize_zero Q hQ N b _ (run_board_zero Q h0 hQ N b h σ t)]

/-- **A protocol that never writes solves, with no token, what it solves.** -/
theorem solves_tokenize_zero (Q : Protocol ℕ ℕ D) (h0 : Q.board0 = 0)
    (hQ : ∀ s v, (Q.act s v).2.1 = 0) (G : PortGraph V D) (h b : V)
    (hs : Solves G h b Q k) : Solves G h b (tokenize .async (D := D) 0 Q) k := by
  rw [tokenize_zero_eq]
  refine ⟨hs.1, fun σ hσ => ?_⟩
  obtain ⟨T, hT⟩ := hs.2 σ hσ
  refine ⟨T, ?_⟩
  rw [run_tokenize_zero Q h0 hQ]
  exact hT

end Simulation

/-! ## The triangle, with no token -/

/-- The triangle algorithm (`Proofs.triangleAlgo`) with the map: two agents, no token. -/
noncomputable def triangleTokensAlgo : MapAlgo .arbitrary .async where
  P w := Proofs.triangleAlgo.P (w : GraphInst).D
  k := 2
  tokens := 0

/-- The coded triangle protocol starts with the whiteboards at `0` ... -/
theorem triangle_board0 (D : ℕ) : (Proofs.triangleAlgo.P D).board0 = 0 := by
  unfold Proofs.triangleAlgo
  match D with
  | 2 => rfl
  | 0 => rfl
  | 1 => rfl
  | _ + 3 => rfl

/-- ... and writes only `0`. -/
theorem triangle_writes_zero (D : ℕ) (s : ℕ) (v : View ℕ D) :
    ((Proofs.triangleAlgo.P D).act s v).2.1 = 0 := by
  unfold Proofs.triangleAlgo
  match D with
  | 2 => rfl
  | 0 => rfl
  | 1 => rfl
  | _ + 3 => rfl

/-- **Two agents with no token solve the triangle** in the generated model. -/
theorem triangleTokensAlgo_solves :
    SolvesAt axes_tokens_map (triangleTokensAlgo : Algo axes_tokens_map) triangleGraphInst := by
  intro b hb
  change Solves triangleGraphInst.G triangleGraphInst.h b
    (tokenize .async (D := 2) 0 (Proofs.triangleAlgo.P 2)) 2
  exact solves_tokenize_zero _ (triangle_board0 2) (triangle_writes_zero 2) _ _ _
    (Proofs.triangleAlgo_solves b hb)

/-- **The generated model of `tokens-map` is not degenerate**: some algorithm (two agents
running the triangle protocol, no token) solves some instance it admits (the triangle).
Together with `Generated.lb_tokens_map`, the lower bound of two agents is not vacuous. -/
theorem tokens_map_nonvacuous :
    ∃ alg w, model_tokens_map.admits alg w ∧ model_tokens_map.Solves alg w :=
  ⟨(triangleTokensAlgo : Algo axes_tokens_map), triangleGraphInst, (fun h => nomatch h),
    triangleTokensAlgo_solves⟩

#print axioms tokens_map_nonvacuous

end MobilityMatters.Survey.BlackHoleSearch.GeneratedTokens
