module

public import MobilityMatters.Survey.BlackHoleSearch.Models.TokensMap
public import MobilityMatters.Papers.BlackHoleTokensMapLogMoves

@[expose] public section

/-!
# Black hole search, `tokens-map`: two agents, `O(n log n)` moves (upper half for hub task 401)

The generated model `Models.model_tokens_map` plays an algorithm's protocol through
`Assemble.BlackHole.tokenize .async τ`: a node's whiteboard is its token count (`0` at the
start), each agent starts with `τ = MapAlgo.tokens` tokens, and a write is clamped to the
tokens available (`tokenCount`, `tokenCarry`).  This file proves the upper half of the
variant's time rows from the papers'-model statement
`Papers.BlackHoleTokensMapLogMoves.two_agents_tokens_log_moves` (hub subtask #452): a protocol
obeying the **token discipline** (each action changes the count on its node by exactly the
change of its agent's own put-down count `used s ≤ τ`) runs unclamped under `tokenize`
(`run_tok`, after `GeneratedTokensMap.run_tokenize_code`, copied here because row-proof files
are not imported), so its solved times and its moves are those of the protocol.

| source | Lean name | status |
|---|---|---|
| [Flocchini2012PingPong] §4, Thms 3-4: two agents, constant tokens, `O(n log n)` moves, in `model_tokens_map` | `two_agents_log_moves` | PROVED for counted, stackable tokens (`τ = 42` per agent, E10), through `two_agents_tokens_log_moves` (hub task 452); the program is the library's own, after [Dobrev2006Searching] §5, not the printed one-pebble algorithm |
| simulation of a disciplined protocol under `tokenize` | `run_tok`, `step_tok` | PROVED |

Deviations (engine findings): **E10** tokens are counts at node centres (stackable, the exact
count visible, a budget `τ` chosen by the algorithm), more than the paper's one identical
pebble per agent, so the theorem does not certify the one-pebble budget; **E3** agents have
distinct identifiers.  The cost is the number of moves before the solved time, worst case over
the black hole and the fair schedules (E6).
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensMapLogMoves

open MobilityMatters.Assemble.BlackHole MobilityMatters.Survey.BlackHoleSearch.Models

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel in
/-- The protocol `P` with its states coded by `f` (decoded by `g`); a copy of
`BlackHoleRingTwoAgents.codeProtocol` with whiteboards left as they are. -/
def codeP {S : Type} {D : ℕ} (P : Protocol S ℕ D) (f : S → ℕ) (g : ℕ → S) : Protocol ℕ ℕ D where
  init i := f (P.init i)
  board0 := P.board0
  act s v :=
    let r := P.act (g s) v
    (f r.1, r.2.1, r.2.2)

/-- Copied from `GeneratedTokensMap.tokenCount_eq` (hub task 401's row file). -/
lemma tokenCount_eq' {x w u u' τ : ℕ} (h : w + u = x + u') (hu : u ≤ τ) (hu' : u' ≤ τ) :
    tokenCount x w (τ - u) = w := by
  unfold tokenCount; split_ifs <;> omega

/-- Copied from `GeneratedTokensMap.tokenCarry_eq`. -/
lemma tokenCarry_eq' {x w u u' τ : ℕ} (h : w + u = x + u') (hu : u ≤ τ) (hu' : u' ≤ τ) :
    tokenCarry x w (τ - u) = τ - u' := by
  unfold tokenCarry; rw [tokenCount_eq' h hu hu']; omega

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel in
/-- The token game with `τ` tokens per agent, written out (copied from
`GeneratedTokensMap.tokP`). -/
def tokP' {D : ℕ} (τ : ℕ) (Q : Protocol ℕ ℕ D) : Protocol ℕ ℕ D :=
  Protocol.mk (fun i => Nat.pair τ (Q.init i)) 0
    (fun s v =>
      let r := Q.act (Nat.unpair s).2 v
      (Nat.pair (tokenCarry v.board r.2.1 (Nat.unpair s).1) r.1,
        tokenCount v.board r.2.1 (Nat.unpair s).1, r.2.2))

open MobilityMatters.Papers.BlackHoleModel in
/-- `tokP'` is the token game. -/
theorem tokenize_eq' {D : ℕ} (τ : ℕ) (Q : Protocol ℕ ℕ D) :
    tokenize .async (D := D) τ Q = tokP' τ Q := rfl

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel in
/-- A configuration of the protocol seen in the token game (copied from
`GeneratedTokensMap.tokCfg`). -/
def tokCfg' {V S : Type} {D k : ℕ} (f : S → ℕ) (τ : ℕ) (used : S → ℕ)
    (c : Config V S ℕ D k) : Config V ℕ ℕ D k :=
  { pos := c.pos, status := c.status, entry := c.entry,
    state := fun i => Nat.pair (τ - used (c.state i)) (f (c.state i)), board := c.board }

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel in
/-- One instant of the token game is one instant of the protocol (after
`GeneratedTokensMap.step_tokenize_code`). -/
theorem step_tok {V S : Type} [DecidableEq V] {D k : ℕ} (Q : Protocol S ℕ D) (f : S → ℕ)
    (g : ℕ → S) (hg : ∀ s, g (f s) = s) (τ : ℕ) (used : S → ℕ) (N : Net V D) (b : V)
    (c : Config V S ℕ D k) (e : Fin k × Bool)
    (hw : ∀ i, c.status i = .here → used (c.state i) ≤ τ ∧
      used (Q.act (c.state i) (viewOf N c i)).1 ≤ τ ∧
      (Q.act (c.state i) (viewOf N c i)).2.1 + used (c.state i) =
        c.board (c.pos i) + used (Q.act (c.state i) (viewOf N c i)).1) :
    step N b (tokP' τ (codeP Q f g)) (tokCfg' f τ used c) e =
      tokCfg' f τ used (step N b Q c e) := by
  obtain ⟨i, x⟩ := e
  cases x with
  | false => simp only [step_false]
  | true =>
    cases hs : c.status i with
    | here =>
      rw [step_here _ _ _ _ i (show (tokCfg' f τ used c).status i = .here from hs),
        step_here _ _ _ _ i hs]
      obtain ⟨hu, hu', heq⟩ := hw i hs
      have hc := tokenCount_eq' heq hu hu'
      have hk := tokenCarry_eq' heq hu hu'
      simp only [actStep, tokCfg', tokP', codeP, viewOf, Nat.unpair_pair, hg] at hc hk ⊢
      rw [hc, hk]
      congr 1
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [Function.update_of_ne hj]
    | transit p =>
      rw [step_transit _ _ _ _ i p (show (tokCfg' f τ used c).status i = .transit p from hs),
        step_transit _ _ _ _ i p hs]
      unfold arriveStep
      by_cases hb : N.nbr (c.pos i) p = b
      · simp only [tokCfg', hb, ↓reduceIte]
      · simp only [tokCfg', hb, ↓reduceIte]
    | dead =>
      rw [step_dead _ _ _ _ i (show (tokCfg' f τ used c).status i = .dead from hs),
        step_dead _ _ _ _ i hs]
    | done o =>
      rw [step_done _ _ _ _ i o (show (tokCfg' f τ used c).status i = .done o from hs),
        step_done _ _ _ _ i o hs]

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel in
/-- The run of the token game is the run of the protocol (after
`GeneratedTokensMap.run_tokenize_code`). -/
theorem run_tok {V S : Type} [DecidableEq V] {D : ℕ} (Q : Protocol S ℕ D) (f : S → ℕ)
    (g : ℕ → S) (hg : ∀ s, g (f s) = s) (τ : ℕ) (used : S → ℕ) (h0 : Q.board0 = 0)
    (hu0 : ∀ n, used (Q.init n) = 0) (N : Net V D) (b h : V) (σ : ℕ → Fin 2 × Bool)
    (hw : Papers.BlackHoleTokensMapLogMoves.TokenDiscipline N b h Q τ used σ) (t : ℕ) :
    run N b h (tokP' τ (codeP Q f g)) σ t = tokCfg' f τ used (run N b h Q σ t) := by
  induction t with
  | zero =>
    show init _ h = tokCfg' f τ used (init Q h)
    simp only [init, tokCfg', tokP', codeP, hu0, Nat.sub_zero, h0]
  | succ t ih =>
    show step N b _ (run N b h _ σ t) (σ t) = tokCfg' f τ used (step N b Q (run N b h Q σ t) (σ t))
    rw [ih, step_tok Q f g hg τ used N b _ (σ t) (hw t)]

/-- **Two agents with the map and tokens locate the black hole with `O(n log n)` moves in the
generated model `model_tokens_map`**: one algorithm of the variant (a team of two, a constant
number of tokens per agent, chosen once) solves every instance, and on every instance, wherever
the black hole is and against every fair schedule, the goal is met within
`C · n · log₂ n + C` moves. -/
theorem two_agents_log_moves :
    ∃ alg : Algo axes_tokens_map, team axes_tokens_map alg = 2 ∧ ∃ C : ℕ,
      ∀ w : GraphInst, SolvesAt axes_tokens_map alg w ∧
        CostBound axes_tokens_map alg w (C * (w.n * Nat.log2 w.n) + C) := by
  obtain ⟨τ, C, hcore⟩ := Papers.BlackHoleTokensMapLogMoves.two_agents_tokens_log_moves
  have hw : ∀ w : GraphInst, _ := fun w =>
    hcore (Fin w.n) w.D w.G w.h w.noLoops w.twoConnected
  choose S Q f g used hg h0 hu0 hrun using hw
  let alg : MapAlgo .arbitrary .async :=
    { P := fun w => codeP (Q w) (f w) (g w), k := 2, tokens := τ }
  refine ⟨alg, rfl, C, fun w => ?_⟩
  have key : ∀ b, b ≠ w.h → ∀ σ : ℕ → Fin 2 × Bool, Papers.BlackHoleModel.Fair σ →
      ∃ T, Papers.BlackHoleModel.Solved (Papers.BlackHoleModel.net w.G) b
          (Papers.BlackHoleModel.run (Papers.BlackHoleModel.net w.G) b w.h
            (tokP' τ (codeP (Q w) (f w) (g w))) σ T) ∧
        movesBefore (Papers.BlackHoleModel.net w.G) b w.h
            (tokP' τ (codeP (Q w) (f w) (g w))) σ T ≤
          C * (w.n * Nat.log2 w.n) + C := by
    intro b hb σ hσ
    obtain ⟨hdisc, T, hT, hm⟩ := hrun w b hb σ hσ
    have hr := run_tok (Q w) (f w) (g w) (hg w) τ (used w) (h0 w) (hu0 w) _ b w.h σ hdisc
    refine ⟨T, ?_, ?_⟩
    · rw [hr]; exact hT
    · have heq : movesBefore (Papers.BlackHoleModel.net w.G) b w.h
            (tokP' τ (codeP (Q w) (f w) (g w))) σ T =
          movesBefore (Papers.BlackHoleModel.net w.G) b w.h (Q w) σ T := by
        classical
        unfold movesBefore
        congr 1
        apply Finset.filter_congr
        intro t _
        rw [hr, hr]
        rfl
      rw [heq]
      simpa [Fintype.card_fin] using hm
  refine ⟨fun b hb => ⟨Nat.zero_lt_two, fun σ hσ => ?_⟩, fun b hb σ hσ => key b hb σ hσ⟩
  obtain ⟨T, hT, -⟩ := key b hb σ hσ
  exact ⟨T, hT⟩

end MobilityMatters.Survey.BlackHoleSearch.TokensMapLogMoves
