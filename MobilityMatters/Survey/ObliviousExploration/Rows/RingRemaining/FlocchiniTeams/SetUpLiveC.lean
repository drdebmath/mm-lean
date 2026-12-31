module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpOcc

@[expose] public section

/-!
# a type-C configuration has a player [Flocchini2013Ring pp.8-9]

Subtask of hub task 2419 (FlocchiniTeams/SetUpLive.lean, `setup_has_player`). See the brief.
`lexLe` is total (`SetUpC.lexLe_total`) and transitive (`SetUpC.lexLe_trans`), so every nonempty list of robots
has a robot of maximal view (`exists_max`); with `kk = k > 0` robots that robot is a leader, and
in a type-C configuration the leaders are the players (`playersC`), stepping to `inward j < n`.

| Item | Lean | Status | `#print axioms` |
|---|---|---|---|
| `lexLe` is total | `SetUpC.lexLe_total` | PROVED | propext, Quot.sound |
| `lexLe` is transitive | `SetUpC.lexLe_trans` | PROVED | propext, Quot.sound |
| a nonempty list has an element of maximal value | `SetUpC.exists_lexLe_max` | PROVED | propext, Quot.sound |
| In a tower-free type-C configuration some robot is a Set-Up player | `setup_player_C` | PROVED | propext, Classical.choice, Quot.sound |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- `lexLe` is total. -/
theorem SetUpC.lexLe_total : ∀ l m : List ℕ, lexLe l m = true ∨ lexLe m l = true
  | [], _ => Or.inl rfl
  | _ :: _, [] => Or.inr rfl
  | a :: l, b :: m => by
    simp only [lexLe, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
    rcases Nat.lt_trichotomy a b with h | rfl | h
    · exact Or.inl (Or.inl h)
    · rcases SetUpC.lexLe_total l m with h | h
      · exact Or.inl (Or.inr ⟨rfl, h⟩)
      · exact Or.inr (Or.inr ⟨rfl, h⟩)
    · exact Or.inr (Or.inl h)

/-- `lexLe` is transitive. -/
theorem SetUpC.lexLe_trans : ∀ l m p : List ℕ, lexLe l m = true → lexLe m p = true → lexLe l p = true
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, h, _ => by simp [lexLe] at h
  | _ :: _, _ :: _, [], _, h => by simp [lexLe] at h
  | a :: l, b :: m, c :: p, h1, h2 => by
    simp only [lexLe, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
      at h1 h2 ⊢
    rcases h1 with h1 | ⟨rfl, h1⟩ <;> rcases h2 with h2 | ⟨rfl, h2⟩
    · exact Or.inl (by omega)
    · exact Or.inl h1
    · exact Or.inl h2
    · exact Or.inr ⟨rfl, SetUpC.lexLe_trans l m p h1 h2⟩

/-- A nonempty list has an element whose value is `lexLe`-maximal. -/
theorem SetUpC.exists_lexLe_max (f : ℕ → List ℕ) :
    ∀ L : List ℕ, L ≠ [] → ∃ j ∈ L, ∀ j' ∈ L, lexLe (f j') (f j) = true
  | [], h => absurd rfl h
  | [a], _ => ⟨a, by simp, fun j' hj' => by
      simp only [List.mem_singleton] at hj'; subst hj'
      rcases SetUpC.lexLe_total (f j') (f j') with h | h <;> exact h⟩
  | a :: b :: L, _ => by
    obtain ⟨j, hj, hmax⟩ := SetUpC.exists_lexLe_max f (b :: L) (by simp)
    rcases SetUpC.lexLe_total (f a) (f j) with h | h
    · refine ⟨j, List.mem_cons_of_mem _ hj, fun j' hj' => ?_⟩
      rcases List.mem_cons.mp hj' with rfl | hj'
      · exact h
      · exact hmax j' hj'
    · refine ⟨a, List.mem_cons_self, fun j' hj' => ?_⟩
      rcases List.mem_cons.mp hj' with rfl | hj'
      · rcases SetUpC.lexLe_total (f j') (f j') with h' | h' <;> exact h'
      · exact SetUpC.lexLe_trans _ _ _ (hmax j' hj') h

/-- In a tower-free type-C configuration some robot is a Set-Up player. -/
theorem setup_player_C (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (c : Fin k → ZMod n) (hfree : ∀ x < n, cfgOf c x ≤ 1)
    (hC : kind n (cfgOf c) = .C) :
    ∃ i : Fin k, ∃ y < n, ((c i).val, y) ∈ setupPlayers n (cfgOf c) := by
  clear hc
  have hn : 0 < n := by omega
  have hK : 0 < kk n (cfgOf c) := by rw [kk_cfgOf n k hn c hfree]; omega
  obtain ⟨j, hj, hmax⟩ := SetUpC.exists_lexLe_max (rview n (cfgOf c)) (robots n (cfgOf c))
    (by simp [robots]; omega)
  have hlead : leader n (cfgOf c) j = true := by
    unfold leader
    exact List.all_eq_true.mpr fun j' hj' => hmax j' hj'
  obtain ⟨hlt, hpos⟩ := pj_occupied n (cfgOf c) hK j
  have hmem : (pj n (cfgOf c) j, inward n (cfgOf c) j) ∈ setupPlayers n (cfgOf c) := by
    unfold setupPlayers
    rw [hC]
    unfold playersC
    exact List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨hj, hlead⟩, rfl⟩
  have hin : inward n (cfgOf c) j < n := by
    unfold inward bw fw
    split <;> exact Nat.mod_lt _ hn
  generalize pj n (cfgOf c) j = x at hlt hpos hmem
  unfold cfgOf ringCount at hpos
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  refine ⟨i, _, hin, ?_⟩
  rw [hi, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  exact hmem

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
