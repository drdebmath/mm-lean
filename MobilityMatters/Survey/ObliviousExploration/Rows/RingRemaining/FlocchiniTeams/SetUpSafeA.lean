module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpOcc

@[expose] public section

/-!
# Set-Up type A: the players move to empty nodes, one player per destination

Subtask of hub task 2395 (FlocchiniTeams/SetUpStep.lean). See the brief.
Source: [Flocchini2013Ring] Algorithmica 65(3) 2013, Section 3.2, pp. 8-12 (type A, p. 9).

A type-A player is an isolated robot `j`: `link j` and `link (j-1)` are false, and every gap is at
least `dmin ≥ 1`, so both gaps around `j` are at least `2` (`iso_gap`). Its forward destination
`fw (pj j) 1` lies strictly inside the gap after `j`, its backward destination `bw (pj j) 1` strictly
inside the gap after `j - 1` (`bw_eq_fw`), so both are empty (`between_empty`). Two forward (or two
backward) destinations coincide only for the same source. A forward destination of `j` equal to a
backward destination of `j'` forces `pj j' = pj j + 2`: inside the gap (empty, contradiction) or,
when the gap is `2`, `j' ≡ j + 1`, but `nbIso` lists the forward destination only when `j + 1` is
not isolated, while `j'` is (`fw_ne_bw`). The hypotheses `hc` and `hK` are not needed.

| Item | Lean | Status | `#print axioms` |
|---|---|---|---|
| type A players: empty destinations, distinct sources have distinct destinations | `playersA_safe` | PROVED | propext, Classical.choice, Quot.sound |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- For `x < 2 * n`, `x % n` is `x` when `x < n` and `x - n` otherwise (one wrap-around of the ring). -/
theorem mod_two_cases (x n : ℕ) (h : x < 2 * n) : x % n = if x < n then x else x - n := by
  split_ifs with hx
  · exact Nat.mod_eq_of_lt hx
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- If `1 ≤ n` and every entry of `l` is at least `1`, then `l.foldr min n` is at least `1`. -/
theorem one_le_foldr_min (n : ℕ) (hn : 1 ≤ n) (l : List ℕ) (hl : ∀ x ∈ l, 1 ≤ x) :
    1 ≤ l.foldr min n := by
  induction l with
  | nil => simpa using hn
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact le_min (hl a (by simp)) (ih fun x hx => hl x (by simp [hx]))

/-- With `1 ≤ n` and at least two robots (`2 ≤ kk n g`), the minimal gap `dmin n g` is at least `1`, since every gap is positive (`gap_pos`). -/
theorem one_le_dmin (n : ℕ) (g : ℕ → ℕ) (hn : 1 ≤ n) (hk : 2 ≤ kk n g) : 1 ≤ dmin n g := by
  unfold dmin
  apply one_le_foldr_min n hn
  intro x hx
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
  exact gap_pos n g hk j

/-- An isolated robot has gaps of at least `2` on both sides. -/
theorem iso_gap (n : ℕ) (g : ℕ → ℕ) (hn : 1 ≤ n) (hk : 2 ≤ kk n g) (j : ℕ)
    (hj : isolated n g j = true) : 2 ≤ gap n g j ∧ 2 ≤ gap n g (j + kk n g - 1) := by
  have h1 := one_le_dmin n g hn hk
  have a := dmin_le_gap n g (by omega) j
  have b := dmin_le_gap n g (by omega) (j + kk n g - 1)
  simp only [isolated, link, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hj
  omega

/-- Injectivity of `pj` on indices modulo the number of robots: if robots `j` and `j'` sit at the same node, then `j ≡ j' (mod kk n g)`. Needs `0 < kk n g`; follows from the occupied list being duplicate-free. -/
theorem pj_inj (n : ℕ) (g : ℕ → ℕ) (hk : 0 < kk n g) (j j' : ℕ) (h : pj n g j = pj n g j') :
    j % kk n g = j' % kk n g := by
  rw [pj_eq n g hk j, pj_eq n g hk j'] at h
  exact (List.Nodup.getElem_inj_iff (occ_pairwise n g).nodup).mp h

/-- Whether a robot is isolated depends only on its index modulo `kk n g`: `j ≡ j' (mod kk n g)` gives `isolated n g j = isolated n g j'`, because the gaps around `j` and `j'` agree. -/
theorem isolated_congr (n : ℕ) (g : ℕ → ℕ) (hk : 0 < kk n g) (j j' : ℕ)
    (h : j % kk n g = j' % kk n g) : isolated n g j = isolated n g j' := by
  have e1 : gap n g j = gap n g j' := by rw [← gap_mod n g j, ← gap_mod n g j', h]
  have h' : (j + kk n g - 1) % kk n g = (j' + kk n g - 1) % kk n g := by
    have := Nat.ModEq.add_right (kk n g - 1) (show j ≡ j' [MOD kk n g] from h)
    rwa [show j + (kk n g - 1) = j + kk n g - 1 by omega,
      show j' + (kk n g - 1) = j' + kk n g - 1 by omega] at this
  have e2 : gap n g (j + kk n g - 1) = gap n g (j' + kk n g - 1) := by
    rw [← gap_mod n g (j + kk n g - 1), ← gap_mod n g (j' + kk n g - 1), h']
  simp only [isolated, link, e1, e2]

/-- The node just before robot `j` lies in the gap after robot `j - 1`. -/
theorem bw_eq_fw (n : ℕ) (g : ℕ → ℕ) (hn : 2 ≤ n) (hk : 2 ≤ kk n g) (j : ℕ) :
    bw n (pj n g j) 1 = fw n (pj n g (j + kk n g - 1)) (gap n g (j + kk n g - 1) - 1) := by
  have hK : 0 < kk n g := by omega
  have e : pj n g (j + kk n g - 1 + 1) = pj n g j := by
    unfold pj; congr 1
    rw [show j + kk n g - 1 + 1 = j + kk n g by omega, Nat.add_mod_right]
  have hg := gap_pos n g hk (j + kk n g - 1)
  have ha := (pj_occupied n g hK j).1
  have hb := (pj_occupied n g hK (j + kk n g - 1)).1
  unfold gap at hg ⊢
  rw [e] at hg ⊢
  unfold bw fw
  rw [sub_mod_eq n _ _ hb ha] at hg ⊢
  rw [Nat.mod_eq_of_lt (show 1 < n by omega)]
  split_ifs at hg ⊢ with hab
  · rw [mod_two_cases _ _ (by omega), mod_two_cases _ _ (by omega)]
    split_ifs <;> omega
  · rw [mod_two_cases _ _ (by omega), mod_two_cases _ _ (by omega)]
    split_ifs <;> omega

theorem mem_playersA (n : ℕ) (g : ℕ → ℕ) (x y : ℕ) (h : (x, y) ∈ playersA n g) :
    ∃ j, isolated n g j = true ∧ x = pj n g j ∧
      ((isolated n g (j + 1) = false ∧ y = fw n (pj n g j) 1) ∨
        (isolated n g (j + kk n g - 1) = false ∧ y = bw n (pj n g j) 1)) := by
  unfold playersA at h
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter] at h
  obtain ⟨j, ⟨_, hiso⟩, q, ⟨hq, _⟩, he⟩ := h
  refine ⟨j, hiso, (Prod.mk.inj he).1.symm, ?_⟩
  have hy := (Prod.mk.inj he).2
  unfold nbIso at hq
  rw [List.mem_append] at hq
  rcases hq with hq | hq
  · split_ifs at hq with hc
    · left
      simp only [List.mem_singleton] at hq
      subst hq
      simp only [Bool.not_eq_true'] at hc
      exact ⟨hc, hy.symm⟩
    · simp at hq
  · split_ifs at hq with hc
    · right
      simp only [List.mem_singleton] at hq
      subst hq
      simp only [Bool.not_eq_true'] at hc
      exact ⟨hc, hy.symm⟩
    · simp at hq

/-- A forward destination of an isolated robot is never the backward destination of another
isolated robot when `j + 1` is not isolated. -/
theorem fw_ne_bw (n : ℕ) (g : ℕ → ℕ) (hn : 2 ≤ n) (hk : 2 ≤ kk n g) (j j' : ℕ)
    (hj : isolated n g j = true) (hj' : isolated n g j' = true)
    (hj1 : isolated n g (j + 1) = false) (he : fw n (pj n g j) 1 = bw n (pj n g j') 1) : False := by
  have hK : 0 < kk n g := by omega
  have ha := pj_occupied n g hK j
  have hb := pj_occupied n g hK j'
  have hg := (iso_gap n g (by omega) hk j hj).1
  -- pj j' = fw (pj j) 2
  have e2 : pj n g j' = fw n (pj n g j) 2 := by
    unfold fw bw at *
    rw [Nat.mod_eq_of_lt (show 1 < n by omega)] at he
    rw [mod_two_cases _ _ (by omega)] at he ⊢
    rw [mod_two_cases _ _ (by omega)] at he
    split_ifs at he ⊢ <;> omega
  rcases Nat.lt_or_ge 2 (gap n g j) with h2 | h2
  · have := between_empty n g j 2 (by omega) h2
    rw [← e2] at this
    omega
  · have hpj : fw n (pj n g j) (gap n g j) = pj n g (j + 1) := by
      have hc := (pj_occupied n g hK (j + 1)).1
      unfold fw gap
      rw [sub_mod_eq n _ _ ha.1 hc]
      split_ifs with hh
      · rw [show pj n g j + (pj n g (j + 1) - pj n g j) = pj n g (j + 1) by omega,
          Nat.mod_eq_of_lt hc]
      · rw [mod_two_cases _ _ (by omega)]
        split_ifs <;> omega
    rw [show gap n g j = 2 by omega] at hpj
    rw [hpj] at e2
    have := isolated_congr n g hK _ _ (pj_inj n g hK _ _ e2)
    rw [hj', hj1] at this
    exact Bool.noConfusion this

theorem playersA_safe (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (c : Fin k → ZMod n) (hfree : ∀ x < n, cfgOf c x ≤ 1) (hK : kind n (cfgOf c) = .A) :
    (∀ x y, (x, y) ∈ playersA n (cfgOf c) → cfgOf c y = 0) ∧
      (∀ x x' y, (x, y) ∈ playersA n (cfgOf c) → (x', y) ∈ playersA n (cfgOf c) → x = x') := by
  set g := cfgOf c
  have hkk : kk n g = k := kk_cfgOf n k (by omega) c hfree
  have hk2 : 2 ≤ kk n g := by omega
  have hK0 : 0 < kk n g := by omega
  have hn : 2 ≤ n := by omega
  refine ⟨?_, ?_⟩
  · intro x y h
    obtain ⟨j, hiso, -, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := mem_playersA n g x y h
    · exact between_empty n g j 1 (by omega) (by have := (iso_gap n g (by omega) hk2 j hiso).1; omega)
    · rw [bw_eq_fw n g hn hk2 j]
      have := (iso_gap n g (by omega) hk2 j hiso).2
      exact between_empty n g _ _ (by omega) (by omega)
  · intro x x' y h h'
    obtain ⟨j, hiso, rfl, hy⟩ := mem_playersA n g x y h
    obtain ⟨j', hiso', rfl, hy'⟩ := mem_playersA n g x' y h'
    have ha := (pj_occupied n g hK0 j).1
    have hb := (pj_occupied n g hK0 j').1
    rcases hy with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> rcases hy' with ⟨h1', e⟩ | ⟨h1', e⟩
    · unfold fw at e
      rw [mod_two_cases _ _ (by omega), mod_two_cases _ _ (by omega)] at e
      split_ifs at e <;> omega
    · exact (fw_ne_bw n g hn hk2 j j' hiso hiso' h1 e).elim
    · exact (fw_ne_bw n g hn hk2 j' j hiso' hiso h1' e.symm).elim
    · unfold bw at e
      rw [Nat.mod_eq_of_lt (show 1 < n by omega)] at e
      rw [mod_two_cases _ _ (by omega), mod_two_cases _ _ (by omega)] at e
      split_ifs at e <;> omega

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
