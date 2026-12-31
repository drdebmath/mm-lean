module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Rules
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ReadingSetupRot
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpOcc
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ReadingSetupReflIdx
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ReadingSetupReflBlocks
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ReadingSetupReflAB2
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ReadingSetupReflB1
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ReadingSetupReflCD

@[expose] public section

/-!
# Set-Up players commute with reflections

Subtask of hub task 2394 (FlocchiniTeams/Reading.lean, `moveOf_spec`). See the brief.
[Flocchini2013Ring] Algorithmica 65(3) 2013, Section 3: Set-Up types pp.8-9, Tower-Creation p.15.

Proof.  The reflection `z ↦ a - z` is the reflection `z ↦ -z` followed by the rotation by `a`
(`sRefl_bw_fw`); rotations are handled by `setupPlayers_rot` (ReadingSetupRot.lean) and keep the
number of robots (`sRefl_sum_rot`).  For the reflection about `0` (`sRefl_zero`) the robot order
reverses (`sRefl_index`, subtask 2900), some link is broken (`sRefl_exists_broken`), the type is
invariant (`sRefl_kind`, subtask 2901), and each type's players commute with the reflection
(`sRefl_playersA`, `sRefl_playersB2` 2903, `sRefl_playersB1` 2904, `sRefl_playersC`,
`sRefl_playersD` 2905; border robots, `mirror`, `blocksBetween` in 2902).

| Item | Lean | Status | `#print axioms` |
|---|---|---|---|
| Set-Up players commute with reflections | `setupPlayers_refl` | PROVED (with subtasks 2900-2905) | propext, Classical.choice, Quot.sound |
| reflection about `0` | `sRefl_zero` | PROVED (with subtasks 2900-2905) | propext, Classical.choice, Quot.sound |
| reflection = reflection about `0`, then rotation | `sRefl_bw_fw` | PROVED | propext |
| rotations keep the number of robots | `sRefl_sum_rot` | PROVED | propext, Classical.choice, Quot.sound |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- `fw n a (bw n 0 z) = bw n a z`: a reflection is the reflection about `0` followed by a rotation. -/
theorem sRefl_bw_fw (n : ℕ) (hn : 0 < n) (a z : ℕ) : fw n a (bw n 0 z) = bw n a z := by
  unfold fw bw
  have h1 : z % n < n := Nat.mod_lt _ hn
  rw [Nat.zero_add, Nat.add_mod_mod, Nat.add_sub_assoc h1.le]

/-- A rotation keeps the number of robots. -/
theorem sRefl_sum_rot (n : ℕ) (hn : 0 < n) (g : ℕ → ℕ) (a : ℕ) :
    ∑ z ∈ Finset.range n, g (fw n a z) = ∑ z ∈ Finset.range n, g z := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [← Fin.sum_univ_eq_sum_range (fun i => g (fw (m + 1) a i)), ← Fin.sum_univ_eq_sum_range g]
  refine Fintype.sum_equiv (Equiv.addRight (⟨a % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ : Fin (m + 1))) _ _ (fun i => ?_)
  simp only [Equiv.coe_addRight, Fin.val_add, fw]
  congr 1
  rw [Nat.add_mod_mod, Nat.add_comm]

/-- The reflection about `0`. -/
theorem sRefl_zero (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (g : ℕ → ℕ) (hsum : ∑ z ∈ Finset.range n, g z = k) (hfree : ∀ z < n, g z ≤ 1)
    (x y : ℕ) (hx : x < n) (hy : y < n) :
    (x, y) ∈ setupPlayers n (fun z => g (bw n 0 z)) ↔
      (bw n 0 x, bw n 0 y) ∈ setupPlayers n g := by
  have hn : 0 < n := by omega
  have hkk : kk n g = k := by
    show (occ n g).length = k
    unfold occ
    exact (filter_length_eq_sum g n hfree).trans hsum
  have hk0 : 0 < kk n g := by omega
  obtain ⟨hK, c, hcK, hσ⟩ := sRefl_index n g hn hk0
  have hbr := sRefl_exists_broken n k (by omega) hkn hc g hsum hfree
  have hkind := sRefl_kind n g hn hk0 c hcK hK hσ hbr
  unfold setupPlayers
  rw [hkind]
  cases h : kind n g with
  | A => exact sRefl_playersA n k hk hkn hc g hsum hfree h x y hx hy
  | B1 => exact sRefl_playersB1 n k hk hkn hc g hsum hfree h x y hx hy
  | B2 => exact sRefl_playersB2 n k hk hkn hc g hsum hfree h x y hx hy
  | C => exact sRefl_playersC n k hk hkn hc g hsum hfree h x y hx hy
  | D => exact sRefl_playersD n k hk hkn hc g hsum hfree h x y hx hy

theorem setupPlayers_refl (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (g : ℕ → ℕ) (hsum : ∑ z ∈ Finset.range n, g z = k) (hfree : ∀ z < n, g z ≤ 1)
    (a x y : ℕ) (hx : x < n) (hy : y < n) :
    (x, y) ∈ setupPlayers n (fun z => g (bw n a z)) ↔
      (bw n a x, bw n a y) ∈ setupPlayers n g := by
  have hn : 0 < n := by omega
  have hfun : (fun z => g (bw n a z)) = fun z => (fun w => g (fw n a w)) (bw n 0 z) := by
    funext z
    show g (bw n a z) = g (fw n a (bw n 0 z))
    rw [sRefl_bw_fw n hn]
  have hrot := setupPlayers_rot n k hk hkn hc g hsum hfree a (bw n 0 x) (bw n 0 y)
    (Nat.mod_lt _ hn) (Nat.mod_lt _ hn)
  rw [sRefl_bw_fw n hn, sRefl_bw_fw n hn] at hrot
  rw [hfun]
  exact (sRefl_zero n k hk hkn hc (fun w => g (fw n a w))
    ((sRefl_sum_rot n hn g a).trans hsum) (fun z _ => hfree _ (Nat.mod_lt _ hn)) x y hx hy).trans
    hrot

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
