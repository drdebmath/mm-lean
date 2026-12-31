module

public import MobilityMatters.Survey.BfsAgents.Dispersed.Phases

@[expose] public section

/-!
# bfs-agents / dispersed: interfaces of the leader election without `λ` (subtask of hub task 3006)

Definitions only (sorry-free), shared by the pieces of hub task 3006 (`exists_leaderPhase`,
[Chand2025Trees] Thm 4.7 and §4.3 without a known `λ`). The route: doubling blocks on the global
clock. Block `k` starts in round `blockStart C k`, lasts `blockLen C k` rounds (even), and runs
the election for the guessed length `guessLen k = 2k+2` with the budget `blockLen C k`, from the
start nodes. The first block whose run reports success ends the phase.

* `maxDeg`: the largest degree; `Fits w L`: every label is below `2^L`;
* `guessLen`, `blockLen`, `blockStart`, `encGuess`: the block schedule and the start record of a
  block (the guess `L` and the budget `B`);
* `GuessSpec`: **the election for one guess** (Alg. 1-6 for the length `L`, with failure detection
  and a success certificate by the leader): from the start nodes with the record `encGuess L B`,
  in round `B` every agent is home, all agree on the flag `ok`, `ok` certifies a `LeaderPost`
  (the reported length is the bit length of the largest label, aggregated over the tree, not the
  guess), and `ok` holds when every label fits `L`, `L ≤ 6 log₂ n + 18` and the budget is at least
  `C (n log n + Δ L log n) + C`;
* `BlockBound`: the arithmetic of the schedule: a block with `n ≤ 2^k` and `k ≤ 3 log₂ n + 8`
  whose budget suffices ends by `C' (n log n + Δ log² n) + C'`.

| source | Lean name | status |
|---|---|---|
| block schedule | `guessLen`, `blockLen`, `blockStart`, `encGuess` | definitions |
| blocks are positive | `blockLen_pos` | PROVED |
| election for one guess | `GuessSpec` | definition |
| schedule arithmetic | `BlockBound` | definition |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The largest degree of the graph. -/
def maxDeg (w : GraphAgentInstance) : ℕ := Finset.univ.sup fun v => w.G.degree v

/-- Every label fits in `L` bits. -/
def Fits (w : GraphAgentInstance) (L : ℕ) : Prop := ∀ i, w.labels i < 2 ^ L

/-- The guessed label length of block `k`. -/
def guessLen (k : ℕ) : ℕ := 2 * k + 2

/-- The length (and budget) of block `k`: even and positive. -/
def blockLen (C k : ℕ) : ℕ := 2 * (C * 2 ^ k + 1)

/-- Every block is positive. -/
theorem blockLen_pos (C k : ℕ) : 0 < blockLen C k := by
  unfold blockLen; omega

/-- The first round of block `k`. -/
def blockStart (C : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => blockStart C k + blockLen C k

/-- The start record of a run with the guess `L` and the budget `B`. -/
def encGuess (L B : ℕ) : ℕ := Nat.pair L B

/-- **The election for one guess `L` with the budget `B`** ([Chand2025Trees] Alg. 1-6 for the
length `L`): agents whose label does not fit stay home and are met by fitting neighbours
(`meetMove_some`), which flag the failure; the leader of a fragment with no outgoing edge
certifies success, aggregates `n`, `m`, the largest degree and the largest label over the tree,
and broadcasts only when the broadcast ends before round `B`. In round `B`: every agent is home,
the flags `ok` agree, a raised flag certifies a `LeaderPost`, and the flag is raised when every
label fits `L`, `L ≤ 6 log₂ n + 18` and `B ≥ C (n log n + Δ L log n) + C`. Records up to round
`B` have `O(log n + L + log B)` bits. -/
def GuessSpec : Prop :=
  ∃ step : Step, ∃ ok : ℕ → Bool, ∃ info : ℕ → LeaderInfo, ∃ C : ℕ,
    ∀ w : GraphAgentInstance, Admitted w → ∀ L B : ℕ, 0 < L → B % 2 = 0 →
      (∀ i, (runFrom step w (homeConf w fun _ => encGuess L B) B i).1 = w.start i) ∧
      (∀ i j, ok (runFrom step w (homeConf w fun _ => encGuess L B) B i).2 =
        ok (runFrom step w (homeConf w fun _ => encGuess L B) B j).2) ∧
      ((∃ i, ok (runFrom step w (homeConf w fun _ => encGuess L B) B i).2 = true) →
        LeaderPost w fun i => info (runFrom step w (homeConf w fun _ => encGuess L B) B i).2) ∧
      (Fits w L → L ≤ 6 * Nat.log2 (instanceSize w) + 18 →
        C * (instanceSize w * Nat.log2 (instanceSize w) +
          maxDeg w * L * Nat.log2 (instanceSize w)) + C ≤ B →
        ∀ i, ok (runFrom step w (homeConf w fun _ => encGuess L B) B i).2 = true) ∧
      RecBound step w (homeConf w fun _ => encGuess L B) B
        (C * (Nat.log2 w.n + L + Nat.size B) + C)

/-- **The arithmetic of the block schedule**: for every constant `C` there is `C'` such that for
`n ≥ 1` and `Δ ≤ n` some block `k` has `n ≤ 2^k` (so labels below `n + n²` fit `guessLen k`),
a budget `blockLen C k` that suffices for `GuessSpec` with the guess `guessLen k`, ends by
`C' (n log n + Δ log² n) + C'`, and has `k ≤ 3 log₂ n + 8` (so `guessLen k ≤ 6 log₂ n + 18`). -/
def BlockBound : Prop :=
  ∀ C : ℕ, ∃ C' : ℕ, ∀ n Δ : ℕ, 1 ≤ n → Δ ≤ n → ∃ k, n ≤ 2 ^ k ∧
    C * (n * Nat.log2 n + Δ * guessLen k * Nat.log2 n) + C ≤ blockLen C k ∧
    blockStart C (k + 1) ≤ C' * (n * Nat.log2 n + Δ * Nat.log2 n ^ 2) + C' ∧
    k ≤ 3 * Nat.log2 n + 8

end MobilityMatters.Survey.BfsAgents.DispersedAbs
