module

public import MobilityMatters.Assemble.BlackHole
public import MobilityMatters.Papers.BlackHoleTokensMapProto
public import MobilityMatters.Papers.BlackHoleTokensMapDiscipline
public import MobilityMatters.Papers.BlackHoleTokensMapSafety
public import MobilityMatters.Papers.BlackHoleTokensMapLiveness
public import MobilityMatters.Papers.BlackHoleTokensMapMoves

@[expose] public section

/-!
# Two agents, a constant number of tokens, `O(n log n)` moves, in the papers' model
(stub of hub task 450, subtask for its tokenize bridge)

[Flocchini2012PingPong], §4, Theorems 3-4: two asynchronous agents with the map, a constant
number of tokens each, locate the black hole with `O(n log n)` moves.  Stated here in the
asynchronous model of `Papers/BlackHoleModel.lean` for a protocol `Q` whose whiteboard is a
**token count** (`ℕ`, `0` at the start) and which obeys the **token discipline**: every action
changes the count on its node by exactly the change of the acting agent's own put-down count
`used s ≤ τ`.  Hub task 450 (`Survey/BlackHoleSearch/TokensMapLogMoves.lean`) turns this into
the generated model `model_tokens_map` through `tokenize` (no write is ever clamped).

The theorem is assembled (hub task 452, 4 Dec 2026) with `τ = 42`, `C = 1000` from the protocol
`BlackHoleTokensMapProto.proto` (piece 2: the "T-marker Dobrev" protocol of the approved design,
over the phases of `Papers/BlackHoleTokensMapPhases.lean`) and its four properties: token
discipline (piece 3), safety (piece 4a), liveness under fair schedules (piece 4b) and the move
bound (piece 5).  Deviations from the paper's model: tokens are stackable and counts visible
(engine finding E10), agents have distinct identifiers (E3) and unbounded memory (E2), and the
protocol depends on the map `G, h`.

| source | Lean | status |
|---|---|---|
| [Flocchini2012PingPong] Thms 3-4: two agents, constant tokens, `O(n log n)` moves | `two_agents_tokens_log_moves` | PROVED (own token program, after [Dobrev2006Searching] §5; not the printed one of [Flocchini2012PingPong]) |
| token discipline | `TokenDiscipline` | definition |
| protocol, discipline, safety, liveness, moves | `BlackHoleTokensMap{Proto,Discipline,Safety,Liveness,Moves}` | PROVED, in these five files |
-/

namespace MobilityMatters.Papers.BlackHoleTokensMapLogMoves

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel

/-- **The token discipline** of a protocol `Q` along the execution with schedule `σ`: at every
instant, an agent at a node has put down `used s ≤ τ` tokens, will have put down at most `τ`
after its action, and its action changes the count on its node by exactly the change of its
put-down count (tokens are conserved and never borrowed from another agent's account). -/
def TokenDiscipline {V S : Type} [DecidableEq V] {D : ℕ} (N : Net V D) (b h : V)
    (Q : Protocol S ℕ D) (τ : ℕ) (used : S → ℕ) (σ : ℕ → Fin 2 × Bool) : Prop :=
  ∀ t i, (run N b h Q σ t).status i = .here →
    used ((run N b h Q σ t).state i) ≤ τ ∧
    used (Q.act ((run N b h Q σ t).state i) (viewOf N (run N b h Q σ t) i)).1 ≤ τ ∧
    (Q.act ((run N b h Q σ t).state i) (viewOf N (run N b h Q σ t) i)).2.1 +
        used ((run N b h Q σ t).state i) =
      (run N b h Q σ t).board ((run N b h Q σ t).pos i) +
        used (Q.act ((run N b h Q σ t).state i) (viewOf N (run N b h Q σ t) i)).1

/-- **Two agents with the map and a constant number `τ` of tokens each locate the black hole
with `O(n log n)` moves** ([Flocchini2012PingPong], Theorems 3-4): for every simple 2-connected
port graph and home base there is a protocol (states coded injectively into `ℕ` by `f`, decoded
by `g`; whiteboards = token counts starting at `0`) obeying the token discipline with `τ`
tokens per agent, which, wherever the black hole `b ≠ h` is and against every fair schedule,
reaches a solved configuration within `C · n · log₂ n + C` moves. -/
theorem two_agents_tokens_log_moves :
    ∃ τ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (D : ℕ) (G : PortGraph V D) (h : V),
      NoLoops G → TwoConnected G →
      ∃ (S : Type) (Q : Protocol S ℕ D) (f : S → ℕ) (g : ℕ → S) (used : S → ℕ),
        (∀ s, g (f s) = s) ∧ Q.board0 = 0 ∧ (∀ i, used (Q.init i) = 0) ∧
        ∀ b, b ≠ h → ∀ σ : ℕ → Fin 2 × Bool, Fair σ →
          TokenDiscipline (net G) b h Q τ used σ ∧
          ∃ T, Solved (net G) b (run (net G) b h Q σ T) ∧
            Assemble.BlackHole.movesBefore (net G) b h Q σ T ≤
              C * (Fintype.card V * Nat.log2 (Fintype.card V)) + C := by
  refine ⟨42, 1000, fun V _ _ D G h hG h2 => ?_⟩
  refine ⟨BlackHoleTokensMapProto.St V, BlackHoleTokensMapProto.proto G h,
    BlackHoleTokensMapProto.enc, BlackHoleTokensMapProto.dec h, BlackHoleTokensMapProto.used,
    BlackHoleTokensMapProto.dec_enc h, BlackHoleTokensMapProto.proto_board0 G h,
    BlackHoleTokensMapProto.used_init G h, fun b hb σ hσ => ⟨?_, ?_⟩⟩
  · exact BlackHoleTokensMapDiscipline.discipline G h b σ
  · obtain ⟨T, hT⟩ := BlackHoleTokensMapLiveness.liveness G h b hG h2 hb σ hσ
    have hS := BlackHoleTokensMapSafety.safety G h b hG h2 hb σ T
    refine ⟨T, ⟨hS.1, fun i hi => ?_⟩, BlackHoleTokensMapMoves.moves_le G h b hG h2 hb σ T⟩
    rcases hT i with hd | ⟨out, ho⟩
    · exact absurd hd hi
    · exact ⟨out, ho, hS.2 i out ho⟩

end MobilityMatters.Papers.BlackHoleTokensMapLogMoves
