module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpOcc
public import MobilityMatters.Survey.ObliviousExploration.Shared.B1pPjInj
public import MobilityMatters.Survey.ObliviousExploration.Shared.B1sDminPos
public import MobilityMatters.Survey.ObliviousExploration.Shared.DupB1FwGap
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Aperiodic
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpB1Leader
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpB1Pairs
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpB1Sym

@[expose] public section

/-!
# Set-Up type B1: the players move to empty nodes, one player per destination

Subtask of hub task 2395 (FlocchiniTeams/SetUpStep.lean). See the brief.
[Flocchini2013Ring] Algorithmica 65(3) 2013 §3.2 pp.8-12 (Set-Up type B1, p.9).

Every type-B1 player is a robot `j` moving to `outward j` (`b1_mem_playersB1`). Such a robot is a
border robot of its block, or the interdistance is at least 2: in the one-leader branch by
`leader_border_B1` (hub task 2541), in the size-2 branch because a block of two robots has no
interior (`b1_border_of_bsize_two`), in the last branch by the definition of the candidates `C`.
The outward node of a border robot lies inside a gap of length at least 2, so it is empty
(`b1_outward_empty`). Two players with the same outward node are equal when both are linked forward
or both are not (`b1_link_out`, `b1_nolink_out`); otherwise they face one gap of length 2 and are robots
`j`, `j + 1` (`b1_facing`), which the one-leader branch excludes (one player) and the two other
branches exclude by `playersB1_pairs_no_facing` (hub task 2542) and `playersB1_sym_no_facing`
(hub task 2543).

| Item | Lean | Status | `#print axioms` |
|---|---|---|---|
| a border robot moves to an empty node | `b1_outward_empty` | PROVED | propext, Classical.choice, Quot.sound |
| two players with one destination, mixed links: b1_facing a gap of length 2 | `b1_facing` | PROVED | propext, Classical.choice, Quot.sound |
| the type-B1 players and their branch facts | `b1_mem_playersB1` | PROVED | propext, Quot.sound |
| type B1 players: empty destinations, distinct sources have distinct destinations | `playersB1_safe` | PROVED (with subtasks 2541, 2542, 2543) | propext, Classical.choice, Quot.sound |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- For `x < 2 * n`, `x % n` is `x` when `x < n` and `x - n` otherwise: one subtraction suffices. -/
theorem b1_mod_lt2 (n : ℕ) (x : ℕ) (h : x < 2 * n) : x % n = if x < n then x else x - n := by
  split_ifs with h1
  · exact Nat.mod_eq_of_lt h1
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- For `1 ≤ s < 2 * n`, taking the predecessor modulo `n` commutes with reducing `s` first: `(s % n + n - 1) % n = (s - 1) % n`. -/
theorem b1_mod_pred (n : ℕ) (s : ℕ) (h1 : 1 ≤ s) (h2 : s < 2 * n) : (s % n + n - 1) % n = (s - 1) % n := by
  rw [b1_mod_lt2 n s h2]
  split_ifs with h
  · rw [b1_mod_lt2 n (s + n - 1) (by omega), b1_mod_lt2 n (s - 1) (by omega)]
    split_ifs <;> omega
  · rw [b1_mod_lt2 n (s - n + n - 1) (by omega), b1_mod_lt2 n (s - 1) (by omega)]
    split_ifs <;> omega

/-- The node `pj n g j` of the `j`-th occupied position depends only on `j` modulo the number `kk n g` of robots. -/
theorem b1_pj_mod' (n : ℕ) (g : ℕ → ℕ) (j : ℕ) : pj n g (j % kk n g) = pj n g j := by simp [pj]

/-- Going once around the ring, `j + kk n g`, gives the same node `pj n g` as `j`. -/
theorem b1_pj_add_kk (n : ℕ) (g : ℕ → ℕ) (j : ℕ) : pj n g (j + kk n g) = pj n g j := by simp [pj]

/-- Moving forward from the node of robot `j` by the gap `gap n g j` (modulo `n`) reaches the node of robot `j + 1`. Needs at least one robot (`hK`). -/
theorem b1_fw_gap (n : ℕ) (g : ℕ → ℕ) (hK : 0 < kk n g) (j : ℕ) : fw n (pj n g j) (gap n g j) = pj n g (j + 1) :=
  fw_gap_pj_succ n g hK j

/-- If there is at least one robot (`hK : 0 < kk n g`) and `i` and `i'` both index occupied positions, i.e. `i < kk n g` and `i' < kk n g`, then robots `i` and `i'` at the same node (`pj n g i = pj n g i'`) are the same index: `i = i'`. -/
theorem b1_pj_inj (n : ℕ) (g : ℕ → ℕ) (hK : 0 < kk n g) (i i' : ℕ) (hi : i < kk n g) (hi' : i' < kk n g)
    (h : pj n g i = pj n g i') : i = i' :=
  pj_inj_of_lt n g hK i i' hi hi' h

/-- Folding `min` over a list `l` of naturals, starting from a positive default `m` (`hm : 0 < m`), stays positive when every element of `l` is positive. The statement is by induction on `l`. -/
theorem b1_foldr_min_pos (m : ℕ) (hm : 0 < m) : ∀ l : List ℕ, (∀ x ∈ l, 0 < x) → 0 < l.foldr min m
  | [], _ => hm
  | a :: l, h => by
    simp only [List.foldr_cons]
    exact lt_min_iff.mpr ⟨h a (by simp), b1_foldr_min_pos m hm l (fun x hx => h x (by simp [hx]))⟩

/-- Old name of `dmin_pos_of_two_le` (Shared/B1sDminPos, hub task 4934). -/
theorem b1_dmin_pos (n : ℕ) (g : ℕ → ℕ) (hn : 0 < n) (hk2 : 2 ≤ kk n g) : 0 < dmin n g :=
  dmin_pos_of_two_le n g hn hk2

/-- On a ring with `0 < n` and at least two robots (`hk2 : 2 ≤ kk n g`), a robot `j` that is not linked forward (`hl : link n g j = false`) has a forward gap `gap n g j` of length at least 2. -/
theorem b1_gap_two_of_nolink (n : ℕ) (g : ℕ → ℕ) (hn : 0 < n) (hk2 : 2 ≤ kk n g) (j : ℕ) (hl : link n g j = false) :
    2 ≤ gap n g j :=
  gap_two_of_nolink n g hn hk2 j hl

/-- Moving one step backward from `x` on a ring with `2 ≤ n` gives `(x + n - 1) % n`: `bw n x 1 = (x + n - 1) % n`. -/
theorem b1_bw_one (n : ℕ) (hn : 2 ≤ n) (x : ℕ) : bw n x 1 = (x + n - 1) % n := by
  unfold bw; rw [Nat.mod_eq_of_lt (by omega : 1 < n)]

/-- The outward node of a border robot (or any robot when the interdistance is at least 2) is
empty. -/
theorem b1_outward_empty (n : ℕ) (g : ℕ → ℕ) (hn : 3 ≤ n) (hk2 : 2 ≤ kk n g) (j : ℕ)
    (hb : link n g j = true → dmin n g = 1 → link n g (j + kk n g - 1) = false) :
    g (outward n g j) = 0 := by
  have hK : 0 < kk n g := by omega
  have hd := b1_dmin_pos n g (by omega) hk2
  unfold outward
  cases hl : link n g j
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact between_empty n g j 1 (by omega) (by have := b1_gap_two_of_nolink n g (by omega) hk2 j hl; omega)
  · simp only [↓reduceIte]
    have hgi : 2 ≤ gap n g (j + kk n g - 1) := by
      have h1 := dmin_le_gap n g hK (j + kk n g - 1)
      by_cases h2 : 2 ≤ dmin n g
      · omega
      · have := hb hl (by omega)
        exact b1_gap_two_of_nolink n g (by omega) hk2 _ this
    have hfw := b1_fw_gap n g hK (j + kk n g - 1)
    rw [show j + kk n g - 1 + 1 = j + kk n g by omega, b1_pj_add_kk] at hfw
    have hlt := Nat.mod_lt (pj n g (j + kk n g - 1) + 1) (show 0 < n by omega)
    have hgl : gap n g (j + kk n g - 1) < n := Nat.mod_lt _ (by omega)
    have := between_empty n g (j + kk n g - 1) (gap n g (j + kk n g - 1) - 1) (by omega) (by omega)
    convert this using 2
    rw [b1_bw_one n (by omega), ← hfw]
    unfold fw
    have ha := (pj_occupied n g hK (j + kk n g - 1)).1
    rw [b1_mod_pred n _ (by omega) (by omega)]
    congr 1
    omega

/-- Two robots, the first linked forward and the second not, with the same outward node: the
second faces a gap of length 2 and the first is the robot after it. -/
theorem b1_facing (n : ℕ) (g : ℕ → ℕ) (hn : 3 ≤ n) (hk2 : 2 ≤ kk n g) (j₁ j₂ : ℕ) (h1 : j₁ < kk n g)
    (l1 : link n g j₁ = true) (l2 : link n g j₂ = false)
    (he : outward n g j₁ = outward n g j₂) :
    gap n g j₂ = 2 ∧ j₁ = (j₂ + 1) % kk n g := by
  have hK : 0 < kk n g := by omega
  unfold outward at he
  rw [l1, l2] at he
  simp only [Bool.false_eq_true, ↓reduceIte] at he
  rw [b1_bw_one n (by omega)] at he
  unfold fw at he
  have ha := (pj_occupied n g hK j₁).1
  have hb := (pj_occupied n g hK j₂).1
  have hab : (pj n g j₂ + 2) % n = pj n g j₁ := by
    rw [b1_mod_lt2 n (pj n g j₁ + n - 1) (by omega), b1_mod_lt2 n (pj n g j₂ + 1) (by omega)] at he
    rw [b1_mod_lt2 n (pj n g j₂ + 2) (by omega)]
    split_ifs at he ⊢ <;> omega
  have hg2 := b1_gap_two_of_nolink n g (by omega) hk2 j₂ l2
  have hg : gap n g j₂ = 2 := by
    by_contra hne
    have := between_empty n g j₂ 2 (by omega) (by omega)
    unfold fw at this
    rw [hab] at this
    have := (pj_occupied n g hK j₁).2
    omega
  refine ⟨hg, ?_⟩
  have hf := b1_fw_gap n g hK j₂
  rw [hg] at hf
  unfold fw at hf
  rw [hab] at hf
  exact b1_pj_inj n g hK j₁ ((j₂ + 1) % kk n g) h1 (Nat.mod_lt _ hK) (hf.trans (b1_pj_mod' n g _).symm)

/-- If `j₁` and `j₂` are both not linked forward (`l1` and `l2` give `link n g j₁ = false` and `link n g j₂ = false`) and move to the same outward node (`he : outward n g j₁ = outward n g j₂`), then they start from the same node: `pj n g j₁ = pj n g j₂`. The hypothesis `hK : 0 < kk n g` supplies at least one robot; `_hn : 3 ≤ n` is part of the signature but not used in the proof. -/
theorem b1_nolink_out (n : ℕ) (g : ℕ → ℕ) (_hn : 3 ≤ n) (hK : 0 < kk n g) (j₁ j₂ : ℕ) (l1 : link n g j₁ = false)
    (l2 : link n g j₂ = false) (he : outward n g j₁ = outward n g j₂) :
    pj n g j₁ = pj n g j₂ := by
  unfold outward fw at he
  rw [l1, l2] at he
  simp only [Bool.false_eq_true, ↓reduceIte] at he
  have ha := (pj_occupied n g hK j₁).1
  have hb := (pj_occupied n g hK j₂).1
  rw [b1_mod_lt2 n _ (by omega), b1_mod_lt2 n (pj n g j₂ + 1) (by omega)] at he
  split_ifs at he <;> omega

/-- If `j₁` and `j₂` are both linked forward (`l1` and `l2` give `link n g j₁ = true` and `link n g j₂ = true`) and move to the same outward node (`he : outward n g j₁ = outward n g j₂`), then they start from the same node: `pj n g j₁ = pj n g j₂`. The hypotheses `hn : 3 ≤ n` and `hK : 0 < kk n g` bound the ring and supply at least one robot. -/
theorem b1_link_out (n : ℕ) (g : ℕ → ℕ) (hn : 3 ≤ n) (hK : 0 < kk n g) (j₁ j₂ : ℕ) (l1 : link n g j₁ = true)
    (l2 : link n g j₂ = true) (he : outward n g j₁ = outward n g j₂) :
    pj n g j₁ = pj n g j₂ := by
  unfold outward at he
  rw [l1, l2] at he
  simp only [↓reduceIte] at he
  rw [b1_bw_one n (by omega), b1_bw_one n (by omega)] at he
  have ha := (pj_occupied n g hK j₁).1
  have hb := (pj_occupied n g hK j₂).1
  rw [b1_mod_lt2 n _ (by omega), b1_mod_lt2 n (pj n g j₂ + n - 1) (by omega)] at he
  split_ifs at he <;> omega

/-- If `m > 0` and the predicate `p` holds at `0` (`h : p 0 = true`), then `takeWhile p` over `List.range m` keeps at least its first element, so its length is at least 1. -/
theorem b1_takeWhile_pos (m : ℕ) (hm : 0 < m) (p : ℕ → Bool) (h : p 0 = true) :
    1 ≤ ((List.range m).takeWhile p).length := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp [List.range_succ_eq_map, h]

/-- A robot in a block of size 2 is a border robot. -/
theorem b1_border_of_bsize_two (n : ℕ) (g : ℕ → ℕ) (hK : 0 < kk n g) (j : ℕ) (h : bsize n g j = 2)
    (hl : link n g j = true) : link n g (j + kk n g - 1) = false := by
  by_contra hc
  have h1 := b1_takeWhile_pos (kk n g) hK (fun t => link n g (j + t)) (by simpa using hl)
  have h2 := b1_takeWhile_pos (kk n g) hK (fun t => link n g (j + kk n g - 1 - t))
    (by simpa using hc)
  unfold bsize fwdRun bwdRun at h
  omega

/-- The players of type B1: robots `j` moving to `outward j`, with the branch facts. -/
theorem b1_mem_playersB1 (n : ℕ) (g : ℕ → ℕ) (x y : ℕ) (h : (x, y) ∈ playersB1 n g) :
    ∃ j < kk n g, x = pj n g j ∧ y = outward n g j ∧
      (((robots n g).filter (leader n g)).length = 1 → leader n g j = true) ∧
      (((robots n g).filter (leader n g)).length ≠ 1 → bsize n g 0 ≠ 2 →
        link n g j ≠ link n g (j + kk n g - 1)) := by
  unfold playersB1 at h
  simp only at h
  split_ifs at h with h1 h2
  · obtain ⟨j, hj, he⟩ := List.mem_map.mp h
    simp only [List.mem_filter, robots, List.mem_range] at hj
    simp only [Prod.mk.injEq] at he
    exact ⟨j, hj.1, he.1.symm, he.2.symm, fun _ => hj.2, fun h' => absurd h1 h'⟩
  · obtain ⟨j, hj, he⟩ := List.mem_map.mp h
    simp only [List.mem_filter, robots, List.mem_range] at hj
    simp only [Prod.mk.injEq] at he
    exact ⟨j, hj.1.1, he.1.symm, he.2.symm, fun h' => absurd h' h1, fun _ h' => absurd h2 h'⟩
  · obtain ⟨j, hj, he⟩ := List.mem_map.mp h
    simp only [List.mem_filter, robots, List.mem_range, Bool.and_eq_true, bne_iff_ne] at hj
    simp only [Prod.mk.injEq] at he
    exact ⟨j, hj.1.1, he.1.symm, he.2.symm, fun h' => absurd h' h1, fun _ _ => hj.1.2.1.1.1⟩

/-- For a tower-free configuration `cfgOf c` (`hfree : ∀ x < n, cfgOf c x ≤ 1`) of `k` robots on a ring of size `n`, with `17 ≤ k`, `k < n` and `Nat.Coprime n k`, in kind `.B1` (`hK : kind n (cfgOf c) = .B1`), every type-B1 player `(x, y) ∈ playersB1 n (cfgOf c)` moves to an empty node (`cfgOf c y = 0`), and two type-B1 players sharing a destination `y` have the same source: `(x, y) ∈ playersB1 n (cfgOf c)` and `(x', y) ∈ playersB1 n (cfgOf c)` imply `x = x'`. -/
theorem playersB1_safe (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (c : Fin k → ZMod n) (hfree : ∀ x < n, cfgOf c x ≤ 1) (hK : kind n (cfgOf c) = .B1) :
    (∀ x y, (x, y) ∈ playersB1 n (cfgOf c) → cfgOf c y = 0) ∧
      (∀ x x' y, (x, y) ∈ playersB1 n (cfgOf c) → (x', y) ∈ playersB1 n (cfgOf c) → x = x') := by
  have hn : 3 ≤ n := by omega
  have hkk : kk n (cfgOf c) = k := kk_cfgOf n k (by omega) c hfree
  have hk2 : 2 ≤ kk n (cfgOf c) := by omega
  have hK0 : 0 < kk n (cfgOf c) := by omega
  -- the blocks all have the size of block 0
  have hall : ∀ j < kk n (cfgOf c), bsize n (cfgOf c) j = bsize n (cfgOf c) 0 := by
    intro j hj
    have hK' := hK
    unfold kind at hK'
    split_ifs at hK' with h1 h2 h3
    have := List.all_eq_true.mp h3 j (by simpa [robots] using hj)
    simpa using this
  -- every player is a border robot (or the interdistance is at least 2)
  have hborder : ∀ x y, (x, y) ∈ playersB1 n (cfgOf c) → ∃ j < kk n (cfgOf c),
      x = pj n (cfgOf c) j ∧ y = outward n (cfgOf c) j ∧
      (((robots n (cfgOf c)).filter (leader n (cfgOf c))).length = 1 →
        leader n (cfgOf c) j = true) ∧
      (link n (cfgOf c) j = true → dmin n (cfgOf c) = 1 →
        link n (cfgOf c) (j + kk n (cfgOf c) - 1) = false) := by
    intro x y h
    obtain ⟨j, hj, hx, hy, hL1, hL2⟩ := b1_mem_playersB1 n (cfgOf c) x y h
    refine ⟨j, hj, hx, hy, hL1, fun hl hd => ?_⟩
    by_cases hL : ((robots n (cfgOf c)).filter (leader n (cfgOf c))).length = 1
    · exact leader_border_B1 n k hk hkn hc c hfree hK j hj (hL1 hL) hd hl
    · by_cases h2 : bsize n (cfgOf c) 0 = 2
      · exact b1_border_of_bsize_two n (cfgOf c) hK0 j ((hall j hj).trans h2) hl
      · have := hL2 hL h2
        rw [hl] at this
        simpa using this.symm
  refine ⟨fun x y h => ?_, fun x x' y h h' => ?_⟩
  · obtain ⟨j, -, -, rfl, -, hb⟩ := hborder x y h
    exact b1_outward_empty n (cfgOf c) hn hk2 j hb
  · obtain ⟨j₁, hj₁, rfl, rfl, hl₁, -⟩ := hborder _ _ h
    obtain ⟨j₂, hj₂, rfl, hy, hl₂, -⟩ := hborder _ _ h'
    by_cases hL : ((robots n (cfgOf c)).filter (leader n (cfgOf c))).length = 1
    · obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hL
      have m1 : j₁ ∈ (robots n (cfgOf c)).filter (leader n (cfgOf c)) :=
        List.mem_filter.mpr ⟨by simpa [robots] using hj₁, hl₁ hL⟩
      have m2 : j₂ ∈ (robots n (cfgOf c)).filter (leader n (cfgOf c)) :=
        List.mem_filter.mpr ⟨by simpa [robots] using hj₂, hl₂ hL⟩
      rw [ha] at m1 m2
      simp only [List.mem_singleton] at m1 m2
      rw [m1, m2]
    · have excl : ∀ j, j < kk n (cfgOf c) → link n (cfgOf c) j = false →
          gap n (cfgOf c) j = 2 →
          (pj n (cfgOf c) j, outward n (cfgOf c) j) ∈ playersB1 n (cfgOf c) →
          (pj n (cfgOf c) ((j + 1) % kk n (cfgOf c)),
            outward n (cfgOf c) ((j + 1) % kk n (cfgOf c))) ∈ playersB1 n (cfgOf c) → False := by
        intro j hj hl hg hm hm'
        by_cases h2 : bsize n (cfgOf c) 0 = 2
        · exact playersB1_pairs_no_facing n k hk hkn hc c hfree hK hL h2 j hj hl hg hm hm'
        · exact playersB1_sym_no_facing n k hk hkn hc c hfree hK hL h2 j hj hl hg hm hm'
      cases e1 : link n (cfgOf c) j₁ <;> cases e2 : link n (cfgOf c) j₂
      · exact b1_nolink_out n (cfgOf c) hn hK0 j₁ j₂ e1 e2 hy
      · exfalso
        obtain ⟨hg, hj⟩ := b1_facing n (cfgOf c) hn hk2 j₂ j₁ hj₂ e2 e1 hy.symm
        rw [hy, hj] at h'
        exact excl j₁ hj₁ e1 hg h h'
      · exfalso
        obtain ⟨hg, hj⟩ := b1_facing n (cfgOf c) hn hk2 j₁ j₂ hj₁ e1 e2 hy
        rw [hj] at h
        rw [hy] at h'
        exact excl j₂ hj₂ e2 hg h' h
      · exact b1_link_out n (cfgOf c) hn hK0 j₁ j₂ e1 e2 hy

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
