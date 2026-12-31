module

public import MobilityMatters.Papers.BlackHoleTokensMapProto
public import MobilityMatters.Assemble.BlackHole
public import MobilityMatters.Papers.BlackHoleTokensMapHistLen
public import MobilityMatters.Papers.BlackHoleTokensMapPhaseMoves

@[expose] public section

/-!
# The move bound of the constant-token protocol (hub task 452, piece 5)

[Flocchini2012PingPong] §4 Theorems 3-4 (`O(n log n)` moves), on [Dobrev2006Searching] §5
Lemma 5.2.  On a simple 2-connected graph with the black hole `b ≠ h`, against every schedule,
the agents of `BlackHoleTokensMapProto.proto` make at most `1000 · n · log₂ n + 1000` moves in
all (before any instant `T`).  Route (design (H)): per agent and adopted phase at most
`20 n + 20` moves (`BlackHoleTokensMapPhaseMoves.moves_agent_le`, piece 5b, structural); at most
`2 log₂ n + 3` adopted events per agent (`BlackHoleTokensMapHistLen.hist_len_le`, piece 5a,
through the safety invariant of piece 4a); the moves before `T` are those of agent `0` plus
those of agent `1` (`movesBefore_le_sum`); and `2 (2L + 4)(20 n + 20) ≤ 1000 n L + 1000` for
`L = log₂ n ≥ 1` (`arith`).

| source | Lean | status |
|---|---|---|
| moves split by agent | `movesBefore_le_sum` | proved |
| the arithmetic | `arith` | proved |
| `O(n log n)` moves ([Flocchini2012PingPong] Theorems 3-4), `C = 1000` | `moves_le` | PROVED, for our own program (from `hist_len_le` and `moves_agent_le`, both proved) |

The program and its phases are our own (tokens are stackable and their counts visible, see
`BlackHoleTokensMapProto`), not the papers' algorithm; only the bound on the moves is proved here,
not that the black hole is located.
-/

namespace MobilityMatters.Papers.BlackHoleTokensMapMoves

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel
open MobilityMatters.Papers.BlackHoleTokensMapProto

variable {V : Type} [Fintype V] [DecidableEq V] {D : ℕ}

/-- The moves before `T` are the moves of agent `0` plus those of agent `1`. -/
lemma movesBefore_le_sum (G : PortGraph V D) (h b : V) (σ : ℕ → Fin 2 × Bool) (T : ℕ) :
    Assemble.BlackHole.movesBefore (net G) b h (proto G h) σ T ≤
      BlackHoleTokensMapPhaseMoves.movesOf G h b σ 0 T + BlackHoleTokensMapPhaseMoves.movesOf G h b σ 1 T := by
  classical
  unfold Assemble.BlackHole.movesBefore BlackHoleTokensMapPhaseMoves.movesOf
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro t ht
  simp only [Finset.mem_filter, Finset.mem_union] at ht ⊢
  obtain ⟨hT, hm⟩ := ht
  rcases Fin.exists_fin_two.mp ⟨(σ t).1, rfl⟩ with h0 | h1
  · left; exact ⟨hT, h0, h0 ▸ hm⟩
  · right; exact ⟨hT, h1, h1 ▸ hm⟩

/-- The arithmetic of the bound: `2 (2L + 4)(20 n + 20) ≤ 1000 n L + 1000` for `L ≥ 1`. -/
lemma arith (n L : ℕ) (hn : 1 ≤ n) (hL : 1 ≤ L) :
    2 * ((2 * L + 3 + 1) * (20 * n + 20)) ≤ 1000 * (n * L) + 1000 := by
  have h1 : n ≤ n * L := Nat.le_mul_of_pos_right n hL
  have h2 : L ≤ n * L := Nat.le_mul_of_pos_left L hn
  have e : 2 * ((2 * L + 3 + 1) * (20 * n + 20)) = 80 * (n * L) + 80 * L + 160 * n + 160 := by
    ring
  omega

/-- **The moves**: at most `1000 · n · log₂ n + 1000` before any instant. -/
theorem moves_le (G : PortGraph V D) (h b : V) (hG : NoLoops G) (h2 : TwoConnected G)
    (hb : b ≠ h) (σ : ℕ → Fin 2 × Bool) (T : ℕ) :
    Assemble.BlackHole.movesBefore (net G) b h (proto G h) σ T ≤
      1000 * (Fintype.card V * Nat.log2 (Fintype.card V)) + 1000 := by
  have hn : 2 ≤ Fintype.card V := by
    have : ({b, h} : Finset V).card = 2 := Finset.card_pair hb
    rw [← this]; exact Finset.card_le_univ _
  have hL : 1 ≤ Nat.log2 (Fintype.card V) := by
    rw [Nat.log2_eq_log_two]; exact Nat.le_log_of_pow_le (by norm_num) (by simpa using hn)
  have hi : ∀ i : Fin 2, BlackHoleTokensMapPhaseMoves.movesOf G h b σ i T ≤
      (2 * Nat.log2 (Fintype.card V) + 3 + 1) * (20 * Fintype.card V + 20) := fun i =>
    (BlackHoleTokensMapPhaseMoves.moves_agent_le G h b hG h2 σ T i).trans
      (Nat.mul_le_mul_right _ (Nat.succ_le_succ (BlackHoleTokensMapHistLen.hist_len_le G h b hG h2 hb σ T i)))
  have := arith (Fintype.card V) _ (by omega) hL
  have h0 := hi 0
  have h1 := hi 1
  have := movesBefore_le_sum G h b σ T
  omega
end MobilityMatters.Papers.BlackHoleTokensMapMoves
