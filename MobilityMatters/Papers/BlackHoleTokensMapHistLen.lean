module

public import MobilityMatters.Papers.BlackHoleTokensMapProto
public import MobilityMatters.Papers.BlackHoleTokensMapSafetyInv

@[expose] public section

/-!
# The number of adopted events (hub task 452, piece 5a)

[Flocchini2012PingPong] §4 Theorems 3-4, on [Dobrev2006Searching] §5 Lemma 5.2 (balanced
phases halve the unexplored set).  On a simple 2-connected graph with the black hole `b ≠ h`,
against every schedule, every agent of `BlackHoleTokensMapProto.proto` has adopted at most
`2 log₂ n + 3` events at every instant.  Route: the history of every agent,
its last (stopping) adoption included, satisfies `BlackHoleTokensMapPhases.PhInvT` by the safety
invariant of piece 4a (`BlackHoleTokensMapSafetyInv.safety_inv`, hub tasks 2653 and 2837), and
`BlackHoleTokensMapPhases.length_le_log` bounds the length of such a history by `2 log₂ n + 2`,
one less than the bound stated here.  The protocol and its phases are our own (tokens are
stackable, see `BlackHoleTokensMapProto`), not the papers' algorithm.

| source | Lean | status |
|---|---|---|
| `O(log n)` phases ([Dobrev2006Searching] Lemma 5.2) | `hist_len_le` | PROVED, for our own program |
-/

namespace MobilityMatters.Papers.BlackHoleTokensMapHistLen

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel
open MobilityMatters.Papers.BlackHoleTokensMapProto

variable {V : Type} [Fintype V] [DecidableEq V] {D : ℕ}

/-- **The phases**: every agent has adopted at most `2 log₂ n + 3` events. -/
theorem hist_len_le (G : PortGraph V D) (h b : V) (hG : NoLoops G) (h2 : TwoConnected G)
    (hb : b ≠ h) (σ : ℕ → Fin 2 × Bool) (T : ℕ) (i : Fin 2) :
    ((run (net G) b h (proto G h) σ T).state i).hist.length ≤
      2 * Nat.log2 (Fintype.card V) + 3 := by
  have hI := (BlackHoleTokensMapSafetyInv.safety_inv G h b hG h2 hb σ T).2 i
  exact (BlackHoleTokensMapPhases.length_le_log hI).trans (Nat.le_succ _)

end MobilityMatters.Papers.BlackHoleTokensMapHistLen
