module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Rules
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Reading
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpSafeA
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpSafeB1
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpSafeB2
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpSafeC

@[expose] public section

/-!
# a Set-Up round keeps the configuration tower-free

Subtask of hub task 2384 (FlocchiniTeams/Program.lean). [Flocchini2013Ring] Algorithmica 65(3) 2013,
Section 3.2 pp.8-12: in the Set-Up phase the players of types A, B1, B2, C move to empty nodes and no
two players reach the same node (used implicitly in the proofs of Lemmas 3.1-3.6).

Proof: a round (`Step`) leaves each robot in place or moves it; by `moveOf_spec` (Reading.lean) a
robot that moves in a tower-free configuration follows a pair of `setupPlayers` (type `D` is excluded:
the configuration is not no-towers-final).  The per-type lemmas `playersA_safe`, `playersB1_safe`,
`playersB2_safe`, `playersC_safe` (siblings SetUpSafeA/B1/B2/C.lean) say every destination is empty
and one destination has one source.  So the new placement is injective: two robots that stay were on
different nodes, a robot that moves lands on an empty node (no robot stays there), and two robots
that move to one node came from one node.  Simultaneous moves of symmetric players are covered by the
second clause of the per-type lemmas.

| Item | Lean | Status |
|---|---|---|
| a Set-Up round keeps the configuration tower-free | `setup_step_towerFree` | PROVED (from the per-type subtasks) |
| `cfgOf` at the node of `z` is `ringCount` | `cfgOf_val` | PROVED |
| tower-free ↔ injective | `injective_of_free`, `free_of_injective` | PROVED |

`#print axioms setup_step_towerFree`: `propext`, `Classical.choice`, `Quot.sound` only (no
`sorryAx`; Reading.lean's `moveOf_spec`, hub task 2394, is proved).  The subtasks SetUpOcc, SetUpSafeA, SetUpSafeB1, SetUpSafeB2, SetUpSafeC (2401-2405) are
proved with no `sorry`.
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- The count at the node of `z`, read through `cfgOf`. -/
theorem cfgOf_val {n k : ℕ} [NeZero n] (c : Fin k → ZMod n) (z : ZMod n) :
    cfgOf c z.val = ringCount c z := by
  unfold cfgOf; rw [ZMod.natCast_zmod_val]

/-- A tower-free placement is injective. -/
theorem injective_of_free {n k : ℕ} [NeZero n] (c : Fin k → ZMod n)
    (hfree : ∀ x < n, cfgOf c x ≤ 1) : Function.Injective c := by
  intro i j hij
  by_contra hne
  have h := hfree (c i).val (ZMod.val_lt _)
  rw [cfgOf_val] at h
  unfold ringCount at h
  have : 1 < (Finset.univ.filter fun l => c l = c i).card :=
    Finset.one_lt_card.mpr ⟨i, by simp, j, by simp [hij], fun e => hne e⟩
  omega

/-- An injective placement is tower-free. -/
theorem free_of_injective {n k : ℕ} {c : Fin k → ZMod n} (hc : Function.Injective c) (x : ℕ) :
    cfgOf c x ≤ 1 := by
  unfold cfgOf ringCount
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  exact hc (ha.trans hb.symm)

theorem setup_step_towerFree (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (c c' : Fin k → ZMod n) (hfree : ∀ x < n, cfgOf c x ≤ 1) (hnot : ¬ IsFinal n (cfgOf c))
    (hstep : Step (program k) n c c') : ∀ x < n, cfgOf c' x ≤ 1 := by
  have : NeZero n := ⟨by omega⟩
  have hinj := injective_of_free c hfree
  have hD : kind n (cfgOf c) ≠ .D := fun h => hnot ⟨hfree, h⟩
  -- the Set-Up players move to empty nodes, one source per destination
  have hsafe : (∀ x y, (x, y) ∈ setupPlayers n (cfgOf c) → cfgOf c y = 0) ∧
      (∀ x x' y, (x, y) ∈ setupPlayers n (cfgOf c) → (x', y) ∈ setupPlayers n (cfgOf c) →
        x = x') := by
    unfold setupPlayers
    cases hK : kind n (cfgOf c) with
    | A => exact playersA_safe n k hk hkn hc c hfree hK
    | B1 => exact playersB1_safe n k hk hkn hc c hfree hK
    | B2 => exact playersB2_safe n k hk hkn hc c hfree hK
    | C => exact playersC_safe n k hk hkn hc c hfree hK
    | D => exact absurd hK hD
  -- every robot stays or moves along a player pair
  have hmove : ∀ i, c' i = c i ∨ ((c i).val, (c' i).val) ∈ setupPlayers n (cfgOf c) := by
    intro i
    rcases hstep i with h | ⟨b, hb⟩
    · exact Or.inl h
    · by_cases he : moveOf (program k) n c i b = c i
      · exact Or.inl (hb.trans he)
      · right
        have hp := (moveOf_spec n k hk hkn hc c (fun x hx => le_trans (hfree x hx) one_le_two) i b).2 he
        rw [← hb] at hp
        unfold PlaysAt at hp
        split_ifs at hp
        exact hp
  have hocc : ∀ i, 0 < cfgOf c (c i).val := by
    intro i
    rw [cfgOf_val]
    unfold ringCount
    exact Finset.card_pos.mpr ⟨i, by simp⟩
  apply fun x _ => free_of_injective (c := c') ?_ x
  intro i j hij
  rcases hmove i with hi | hi <;> rcases hmove j with hj | hj
  · exact hinj (hi.symm.trans (hij.trans hj))
  · have h0 := hsafe.1 _ _ hj
    rw [← hij, hi] at h0
    exact absurd h0 (Nat.pos_iff_ne_zero.mp (hocc i))
  · have h0 := hsafe.1 _ _ hi
    rw [hij, hj] at h0
    exact absurd h0 (Nat.pos_iff_ne_zero.mp (hocc j))
  · rw [hij] at hi
    exact hinj (ZMod.val_injective n (hsafe.2 _ _ _ hi hj))

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
