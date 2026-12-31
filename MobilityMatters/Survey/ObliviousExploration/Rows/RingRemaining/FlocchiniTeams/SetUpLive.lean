module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Rules
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpLiveA
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpLiveB2
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpLiveC
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpLiveB1Pairs
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpLiveB1Sym

@[expose] public section

/-!
# a Set-Up configuration has a player [Flocchini2013Ring pp.8-9]

Subtask of hub task 2396 (FlocchiniTeams/SetUpTerm.lean). Each type names its players (pp.8-9):
type A (`SetUpLiveA`, hub 2571), B2 (`SetUpLiveB2`, 2572), C (`SetUpLiveC`, 2573), B1 with several
leaders and blocks of size 2 (`SetUpLiveB1Pairs`, 2574) or of another size (`SetUpLiveB1Sym`, 2575);
B1 with a single leader is proved here (the leader plays). Type D is excluded by `¬ IsFinal`.

| Item | Lean | Status | `#print axioms` |
|---|---|---|---|
| a robot index names a robot | `live_robot_of_pj` | PROVED | propext, Classical.choice, Quot.sound |
| B1, one leader: the leader plays | `setup_player_B1_one` | PROVED | propext, Classical.choice, Quot.sound |
| every tower-free, not no-towers-final configuration has a Set-Up player | `setup_has_player` | PROVED (with subtasks 2571-2575) | propext, Classical.choice, Quot.sound |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- The node of robot `j` of a tower-free configuration holds a robot of `c`. -/
theorem live_robot_of_pj (n k : ℕ) (hn : 0 < n) (hk : 0 < k) (c : Fin k → ZMod n)
    (hfree : ∀ x < n, cfgOf c x ≤ 1) (j : ℕ) : ∃ i : Fin k, (c i).val = pj n (cfgOf c) j := by
  have hK : 0 < kk n (cfgOf c) := by rw [kk_cfgOf n k hn c hfree]; exact hk
  obtain ⟨hlt, hpos⟩ := pj_occupied n (cfgOf c) hK j
  generalize pj n (cfgOf c) j = x at hlt hpos ⊢
  unfold cfgOf ringCount at hpos
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  refine ⟨i, ?_⟩
  rw [hi, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

/-- The node next to a border robot is a node of the ring. -/
theorem live_outward_lt (n : ℕ) (hn : 0 < n) (g : ℕ → ℕ) (j : ℕ) : outward n g j < n := by
  unfold outward bw fw
  split <;> exact Nat.mod_lt _ hn

/-- Type B1 with a single leader: the leader plays. -/
theorem setup_player_B1_one (n k : ℕ) (hkn : k < n) (hk0 : 0 < k)
    (c : Fin k → ZMod n) (hfree : ∀ x < n, cfgOf c x ≤ 1) (hB : kind n (cfgOf c) = .B1)
    (hL : ((robots n (cfgOf c)).filter (leader n (cfgOf c))).length = 1) :
    ∃ i : Fin k, ∃ y < n, ((c i).val, y) ∈ setupPlayers n (cfgOf c) := by
  have hn : 0 < n := by omega
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hL
  have hmem : a ∈ (robots n (cfgOf c)).filter (leader n (cfgOf c)) := by rw [ha]; simp
  obtain ⟨i, hi⟩ := live_robot_of_pj n k hn hk0 c hfree a
  refine ⟨i, outward n (cfgOf c) a, live_outward_lt n hn _ a, ?_⟩
  unfold setupPlayers
  rw [hB]
  unfold playersB1
  simp only
  simp only [hL, ↓reduceIte]
  rw [hi]
  exact List.mem_map.mpr ⟨a, hmem, rfl⟩

/-- **Liveness of Set-Up** ([Flocchini2013Ring] pp.8-9): a tower-free configuration that is not
no-towers-final has a Set-Up player. -/
theorem setup_has_player (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (c : Fin k → ZMod n) (hfree : ∀ x < n, cfgOf c x ≤ 1) (hnot : ¬ IsFinal n (cfgOf c)) :
    ∃ i : Fin k, ∃ y < n, ((c i).val, y) ∈ setupPlayers n (cfgOf c) := by
  have hD : kind n (cfgOf c) ≠ .D := fun h => hnot ⟨hfree, h⟩
  cases hK : kind n (cfgOf c) with
  | A => exact setup_player_A n k hk hkn hc c hfree hK
  | B2 => exact setup_player_B2 n k hk hkn hc c hfree hK
  | C => exact setup_player_C n k hk hkn hc c hfree hK
  | D => exact absurd hK hD
  | B1 =>
    by_cases hL : ((robots n (cfgOf c)).filter (leader n (cfgOf c))).length = 1
    · exact setup_player_B1_one n k hkn (by omega) c hfree hK hL
    · by_cases h2 : bsize n (cfgOf c) 0 = 2
      · exact setup_player_B1_pairs n k hk hkn hc c hfree hK hL h2
      · exact setup_player_B1_sym n k hk hkn hc c hfree hK hL h2

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
