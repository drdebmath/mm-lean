module

public import MobilityMatters.Survey.BfsAgents.Dispersed.LevelBfsDefs
public import MobilityMatters.Survey.BfsAgents.Dispersed.DegBfsCoreDefs

@[expose] public section

/-!
# bfs-agents / dispersed: shared helper lemmas (dedup batch 21)

One declaration for helper statements that used to be proved separately in several files of
`BfsAgents/Dispersed/`. Imports only the definition files `LevelBfsDefs` and `DegBfsCoreDefs`.

| statement | Lean name |
|---|---|
| a port degree is at most `n` | `degree_le_n` |
| level-BFS records are read back | `lvView_lvCode` |
| bit size of a paired record | `size_pair_le` |
| an admitted instance: connected, injective start, `k = n` | `admitted_parts` |
| `Nat.size x ≤ x` | `nat_size_le_self` |
| `Nat.size (a * b) ≤ Nat.size a + Nat.size b` | `nat_size_mul_le` |
| a frozen degree-BFS round keeps the record | `dbStep_frozen` |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- A port degree is at most `n`: the neighbours behind distinct ports are distinct nodes. -/
theorem degree_le_n (w : GraphAgentInstance) (v : Fin w.n) : w.G.degree v ≤ w.n := by
  have hinj : Function.Injective
      (fun q : Fin (w.G.degree v) => w.G.nbr v (Fin.castLE (w.G.degree_le v) q)) := by
    intro p q hpq
    by_contra hne
    exact w.G.nbr_inj v _ _ (by simp) (by simp)
      (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))) hpq
  simpa using Fintype.card_le_of_injective _ hinj

/-- The level-BFS rule's own records are read back exactly: `lvView (lvCode s) = s`. -/
theorem lvView_lvCode (s : LvState) : lvView (lvCode s) = s := by
  obtain ⟨info, lev, par, ptr, rst, away, clk⟩ := s
  cases rst <;> simp [lvView, lvCode]

/-- The bit size of a paired record: `Nat.size (Nat.pair a b) ≤ 2 (size a + size b) + 2`. -/
theorem size_pair_le (a b : ℕ) : Nat.size (Nat.pair a b) ≤ 2 * (Nat.size a + Nat.size b) + 2 := by
  rw [Nat.size_le]
  have h1 := Nat.pair_lt_max_add_one_sq a b
  have ha : a < 2 ^ (Nat.size a + Nat.size b) :=
    lt_of_lt_of_le (Nat.lt_size_self a) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hb : b < 2 ^ (Nat.size a + Nat.size b) :=
    lt_of_lt_of_le (Nat.lt_size_self b) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hm : max a b + 1 ≤ 2 ^ (Nat.size a + Nat.size b) := by
    rcases max_choice a b with h | h <;> rw [h] <;> omega
  have hsq : (max a b + 1) ^ 2 ≤ 2 ^ (2 * (Nat.size a + Nat.size b) + 2) := by
    calc (max a b + 1) ^ 2 ≤ (2 ^ (Nat.size a + Nat.size b)) ^ 2 := Nat.pow_le_pow_left hm 2
      _ = 2 ^ (2 * (Nat.size a + Nat.size b)) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ (2 * (Nat.size a + Nat.size b) + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- What an admitted instance gives: a connected graph, an injective start and `k = n`. -/
theorem admitted_parts {w : GraphAgentInstance} (hw : Admitted w) :
    w.H.Connected ∧ Function.Injective w.start ∧ w.team = w.n := by
  obtain ⟨⟨-, -, -, -, hinit, htop, -⟩, hteam⟩ := hw
  exact ⟨htop, hinit, hteam⟩

/-- A number has at most as many bits as its value: `Nat.size x ≤ x`. -/
theorem nat_size_le_self (x : ℕ) : Nat.size x ≤ x := by
  rw [Nat.size_le]; exact Nat.lt_two_pow_self

/-- Bit size is subadditive under multiplication: `Nat.size (a * b) ≤ Nat.size a + Nat.size b`. -/
theorem nat_size_mul_le (a b : ℕ) : Nat.size (a * b) ≤ Nat.size a + Nat.size b := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)

/-- A degree-BFS round past the cutoff (`dbCut ≤ clk`) keeps the record and does not move. -/
theorem dbStep_frozen (d : ℕ) (arr : ℕ → ℕ) (l r : ℕ) (obs : Multiset (ℕ × ℕ))
    (h : dbCut (dbView r).info ≤ (dbView r).clk) : dbStep d arr l r obs = (r, none) := by
  simp only [dbStep, h, ↓reduceIte]

end MobilityMatters.Survey.BfsAgents.DispersedAbs
