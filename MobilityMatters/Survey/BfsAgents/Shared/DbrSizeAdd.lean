module

public import MobilityMatters.Survey.BfsAgents.Dispersed.LevelBfsDefs

@[expose] public section

/-!
# bfs-agents: bit size under addition (shared helper, dedup of `dbr_size_add`)

One proof of `Nat.size (a + b) ≤ Nat.size a + Nat.size b + 1`, which used to be copied in
`Dispersed/DegBfsRec.lean` (`dbr_size_add`) and `Dispersed/LevelBfsRec.lean` (`lvr_size_add`).
Both keep their names as thin applications (task #5096). Imports only `LevelBfsDefs`, like
`Shared/LhArith.lean`. No survey claim.

| Source | Lean name | Status |
|---|---|---|
| bit lengths add with one carry bit: `size (a + b) ≤ size a + size b + 1` | `nat_size_add_le` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

/-- Bit size under addition: `Nat.size (a + b) ≤ Nat.size a + Nat.size b + 1` (one carry bit). -/
theorem nat_size_add_le (a b : ℕ) : Nat.size (a + b) ≤ Nat.size a + Nat.size b + 1 := by
  rw [Nat.size_le]
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  have h1 : 2 ^ Nat.size a ≤ 2 ^ (Nat.size a + Nat.size b) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ Nat.size b ≤ 2 ^ (Nat.size a + Nat.size b) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_succ]
  omega

end MobilityMatters.Survey.BfsAgents.DispersedAbs
