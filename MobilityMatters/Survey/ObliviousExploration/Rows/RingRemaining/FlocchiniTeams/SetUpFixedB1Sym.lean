module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpFixedData
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpStep
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpFixedB1SymForward
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpFixedB1SymBackward
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpFixedB1SymTarget

@[expose] public section

/-!
# Fixed-interdistance progress of symmetric type B1 with larger blocks

Subtask of hub task 2422, [Flocchini2013Ring] Lemmas 3.1–3.5, pp. 10–13, in atomic rounds.

Proof of `fixed_setup_B1_sym` with `s = bsize 0`, the common block size. Every robot has block size
`s`, so the second clause of `FixedSetupTransfer` is vacuous. A mover is a branch-3 player of
`playersB1` (`moveOf_spec`). Either the round already shows progress, or some mover steps toward a
block whose `s` robots all stay (`fixed_b1_sym_target`, SetUpFixedB1SymTarget); that mover joins the block or is isolated
next to it (`fixed_b1_sym_forward`, `fixed_b1_sym_backward`, SetUpFixedB1SymForward/Backward).

| Source item | Lean | Status |
|---|---|---|
| Fixed-interdistance progress of symmetric type B1 with larger blocks | `fixed_setup_B1_sym` | PROVED from the three subtasks |
| A forward mover approaching an unchanged block joins it or is isolated next to it | `fixed_b1_sym_forward` | PROVED (hub tasks 3025–3027) |
| A backward mover approaching an unchanged block joins it or is isolated next to it | `fixed_b1_sym_backward` | PROVED (hub tasks 3025–3027) |
| Some mover approaches an unchanged block, or progress already holds | `fixed_b1_sym_target` | PROVED (hub tasks 3025–3027) |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

theorem fixed_setup_B1_sym (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (c c' : Fin k → ZMod n) (hr : FixedSetupRound n k c c') (hne : c' ≠ c)
    (hB : kind n (cfgOf c) = .B1)
    (hL : ((robots n (cfgOf c)).filter (leader n (cfgOf c))).length ≠ 1)
    (h2 : bsize n (cfgOf c) 0 ≠ 2) :
    ∃ s, FixedSetupTransfer s c c' := by
  have : NeZero n := ⟨by omega⟩
  have hfree := hr.free
  set g := cfgOf c with hg
  -- all blocks have the size of block 0
  have hall : ∀ j < kk n g, bsize n g j = bsize n g 0 := by
    intro j hj
    have hK' := hB
    unfold kind at hK'
    split_ifs at hK' with h1 h2 h3
    have := List.all_eq_true.mp h3 j (by simpa [robots] using hj)
    simpa using this
  have hsize : ∀ i, fixedBlockSize c i = bsize n g 0 := by
    intro i
    unfold fixedBlockSize
    apply hall
    have hm : (c i).val ∈ occ n g := by
      rw [mem_occ]
      refine ⟨ZMod.val_lt _, ?_⟩
      rw [hg, cfgOf_val]
      unfold ringCount
      exact Finset.card_pos.mpr ⟨i, by simp⟩
    exact List.idxOf_lt_length_of_mem hm
  -- a robot that moves is a player
  have hmov : ∀ i, c' i ≠ c i → ((c i).val, (c' i).val) ∈ playersB1 n g := by
    intro i hne
    rcases hr.step i with h | ⟨b, h⟩
    · exact absurd h hne
    · rw [h] at hne ⊢
      have hp := (moveOf_spec n k hk hkn hc c
        (fun x hx => le_trans (hfree x hx) (by omega)) i b).2 hne
      unfold PlaysAt at hp
      rw [ite_eq_left_of_eq_true _ _ (eq_true hfree)] at hp
      unfold setupPlayers at hp
      rwa [hB] at hp
  refine ⟨bsize n g 0, by unfold bsize; omega, fun i hi => by rw [hsize i] at hi; omega, ?_⟩
  have hfin : (∃ i, bsize n g 0 < fixedBlockSize c' i) ∨
      (kind n (cfgOf c') = .A ∧ bsize n g 0 ≤ fixedATargetSize n (cfgOf c')) := by
    rcases fixed_b1_sym_target n k hk hkn hc c c' hr hne hB hL h2 hmov with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · obtain ⟨j0, hj0, i0, hi0, hm0, hT | hT⟩ := h
      · rcases fixed_b1_sym_forward n k hk hkn hc c c' hr hB hL h2 hmov j0 hj0 i0 hi0 hm0
          hT.1 hT.2 with h' | h'
        · exact Or.inl ⟨i0, h'⟩
        · exact Or.inr h'
      · rcases fixed_b1_sym_backward n k hk hkn hc c c' hr hB hL h2 hmov j0 hj0 i0 hi0 hm0
          hT.1 hT.2 with h' | h'
        · exact Or.inl ⟨i0, h'⟩
        · exact Or.inr h'
  rcases hfin with ⟨i, hi⟩ | h
  · exact Or.inl ⟨i, (hsize i).le, hi⟩
  · exact Or.inr h

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
